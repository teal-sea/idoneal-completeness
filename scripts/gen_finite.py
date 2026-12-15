#!/usr/bin/python3 -I
"""Generate IdonealCompleteness/FiniteRange.lean (finite idoneal completeness, n <= N).

Mathematics.  n = a*b + b*c + a*c with 0 < a < b < c  <=>  with s = a+b,
n = a*b + s*c, c > b.  So a pair (a, b), 0 < a < b, "kills" n (n is not idoneal)
iff  n % s = (a*b) % s  and  a*b + (b+1)*s <= n.   (wOK in the Lean file)

Three stages, all checked by the Lean kernel via `decide +kernel` (plain kernel
reduction, NO Lean.ofReduceBool, NO native_decide):
  stage 1: pairs with s | 2520, cost <= T          -> depends only on n % 2520
  stage 2: pairs with s | 360360, cost <= T         -> depends only on n % 360360
  stage 3: for the (few) n in [T, N] surviving stages 1+2: a greedy-chosen list of
           further pairs (any s) plus one dedicated pair per leftover n.
  small  : n < T checked by brute force over all pairs (a, b) in a small box.
The kernel check `bigCheck` walks (r1 < 2520, j < 143, k < N/360360+1) with
short-circuiting, so cost ~ 2520 + survivors * 143 + stage-3 numbers.

Usage:  python3 -I scripts/gen_finite.py [N] > IdonealCompleteness/FiniteRange.lean
(also self-checks the pair lists against every n in [T, N] with numpy).
"""
import sys, heapq
import numpy as np

N = int(sys.argv[1]) if len(sys.argv) > 1 else 4_000_000
T = 400
M1, M2 = 2520, 360360
S3 = 300
STOP = 4  # stop greedy when best pair kills fewer than this many remaining numbers

KNOWN = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28,
         30, 33, 37, 40, 42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105,
         112, 120, 130, 133, 165, 168, 177, 190, 210, 232, 240, 253, 273, 280, 312,
         330, 345, 357, 385, 408, 462, 520, 760, 840, 1320, 1365, 1848]


def cost(a, b):
    return a * b + (b + 1) * (a + b)


def pairs_with(divisor_of, not_divisor_of=None):
    out = []
    for s in range(3, divisor_of + 1):
        if divisor_of % s:
            continue
        if not_divisor_of is not None and not_divisor_of % s == 0:
            continue
        for a in range(1, (s + 1) // 2):
            b = s - a
            if a < b and cost(a, b) <= T:
                out.append((a, b))
    return out


L1 = pairs_with(M1)
L2 = pairs_with(M2, M1)
assert all(M1 % (a + b) == 0 for a, b in L1) and all(M2 % (a + b) == 0 for a, b in L2)

import json, os
CACHE = os.environ.get("IDONEAL_GEN_CACHE")  # optional json cache of the (slow) greedy search
if CACHE and os.path.exists(CACHE):
    _d = json.load(open(CACHE))
    assert _d["N"] == N and _d["T"] == T
    L3 = [tuple(p) for p in _d["L3"]]
else:
    ns = np.arange(N + 1, dtype=np.int64)


    def kill_mask(a, b):
        s = a + b
        return (ns >= cost(a, b)) & (ns % s == (a * b) % s)


    alive = ns >= T
    for a, b in L1 + L2:
        alive &= ~kill_mask(a, b)
    knownarr = np.zeros(N + 1, dtype=bool)
    knownarr[KNOWN] = True
    alive &= ~knownarr
    rest = ns[alive]
    sys.stderr.write(f"stage1+2 pairs {len(L1)}+{len(L2)}; stage-3 numbers (non-known) {len(rest)}\n")

    # candidate pairs for stage 3
    cands = [(a, s - a) for s in range(3, S3 + 1) for a in range(1, (s + 1) // 2)
             if a < s - a and cost(a, s - a) <= N]
    heap = []
    for i, (a, b) in enumerate(cands):
        s = a + b
        cnt = int(np.count_nonzero((rest >= cost(a, b)) & (rest % s == (a * b) % s)))
        if cnt:
            heapq.heappush(heap, (-cnt, i))
    L3 = []
    while heap and len(rest):
        negc, i = heapq.heappop(heap)
        a, b = cands[i]
        s = a + b
        msk = (rest >= cost(a, b)) & (rest % s == (a * b) % s)
        cnt = int(np.count_nonzero(msk))
        if cnt == 0:
            continue
        if heap and cnt < -heap[0][0]:
            heapq.heappush(heap, (-cnt, i))
            continue
        if cnt < STOP:
            break
        L3.append((a, b))
        rest = rest[~msk]
    sys.stderr.write(f"greedy pairs {len(L3)}; leftover numbers {len(rest)}\n")


    def find_pair(n):
        s = 3
        while True:
            for a in range(1, (s + 1) // 2):
                b = s - a
                if a < b and cost(a, b) <= n and n % s == (a * b) % s:
                    return (a, b)
            s += 1


    for n in rest.tolist():
        p = find_pair(n)
        if p not in L3:
            L3.append(p)

    # self-check: every n in [T, N] is known or killed by some pair
    alive = ns >= T
    for a, b in L1 + L2 + L3:
        alive &= ~kill_mask(a, b)
    alive &= ~knownarr
    assert not alive.any(), "uncovered numbers remain"
    sys.stderr.write(f"L1={len(L1)} L2={len(L2)} L3={len(L3)}; self-check OK for [{T}, {N}]\n")


    if CACHE:
        json.dump({"N": N, "T": T, "L3": L3}, open(CACHE, "w"))


def lst(xs):
    return "[" + ", ".join(f"({a}, {b})" for a, b in xs) + "]"


def wrap(s, width=96):
    out, line = [], ""
    for tok in s.split(", "):
        if len(line) + len(tok) + 2 > width:
            out.append(line.rstrip())
            line = "    "
        line += tok + ", "
    out.append(line.rstrip().rstrip(","))
    return "\n".join(out)


TEMPLATE = r"""module

public import IdonealCompleteness.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Finite range completeness for idoneal numbers, and the inert-prime bridge

GENERATED by `scripts/gen_finite.py` (data lists and constants); do not edit by hand.

* `idoneal_mem_known_of_le_cutoff`, `idoneal_mem_known_of_le_four_million`:
  every idoneal `n ≤ @@N@@` is in `knownIdonealNumbers`.
* `idoneal_not_dvd_add_sq`: elementary inert-prime bridge.

No compiled-code evaluation axiom: the big finite checks are closed by `decide +kernel`, i.e. plain
kernel reduction of `Decidable.decide`, which uses no axiom beyond the base ones.
-/

@[expose] public section

namespace Idoneal

/-- `(a, b)` kills `n`: `n = a*b + (a+b)*c` for some `c > b`. -/
def wOK (n a b : ℕ) : Bool :=
  Nat.beq (n % (a + b)) ((a * b) % (a + b)) && Nat.ble (a * b + (b + 1) * (a + b)) n &&
    Nat.ble 1 a && Nat.ble (a + 1) b

theorem not_idoneal_of_wOK {n a b : ℕ} (h : wOK n a b = true) : ¬ IsIdoneal n := by
  simp only [wOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hm, hc⟩, ha⟩, hab⟩ := h
  rintro ⟨_, hne⟩
  apply hne
  have hab' : a * b ≤ n := le_trans (Nat.le_add_right _ _) hc
  have hdiv : (a + b) ∣ n - a * b :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm)
  obtain ⟨c, hcdef⟩ := hdiv
  have hbc : b < c := by
    have h1 : (b + 1) * (a + b) ≤ (a + b) * c := by
      have : n - a * b ≥ (b + 1) * (a + b) := by omega
      rw [← hcdef]; exact this
    have h2 : (b + 1) * (a + b) ≤ c * (a + b) := by linarith [mul_comm c (a + b)]
    have := Nat.le_of_mul_le_mul_right h2 (by omega)
    omega
  refine ⟨a, b, c, ha, hab, hbc, ?_⟩
  have e : (a + b) * c = a * c + b * c := by ring
  omega

/-- residue `r` is hit by some pair of `L` (modulus `s = a+b`). -/
def killed (L : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  L.any fun p => Nat.beq (r % (p.1 + p.2)) ((p.1 * p.2) % (p.1 + p.2))

/-- every pair in `L` is well formed, has `s ∣ M` and cost `≤ T`. -/
def okPairs (L : List (ℕ × ℕ)) (M T : ℕ) : Bool :=
  L.all fun p => Nat.ble 1 p.1 && Nat.ble (p.1 + 1) p.2 && Nat.beq (M % (p.1 + p.2)) 0 &&
    Nat.ble (p.1 * p.2 + (p.2 + 1) * (p.1 + p.2)) T

theorem not_idoneal_of_killed {L : List (ℕ × ℕ)} {M T n : ℕ} (hL : okPairs L M T = true)
    (hn : T ≤ n) (hk : killed L (n % M) = true) : ¬ IsIdoneal n := by
  simp only [killed, List.any_eq_true, Nat.beq_eq] at hk
  obtain ⟨p, hp, hpm⟩ := hk
  have h := List.all_eq_true.mp hL p hp
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  apply not_idoneal_of_wOK (a := p.1) (b := p.2)
  simp only [wOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  refine ⟨⟨⟨?_, by omega⟩, h1⟩, h2⟩
  rw [← Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero h3)]
  exact hpm

/-- The 65 known idoneal numbers as a list. -/
def knownL : List ℕ :=
  [@@KNOWN@@]

theorem knownL_sub : ∀ n ∈ knownL, n ∈ knownIdonealNumbers := by decide +kernel

/-- Stage 1: pairs with `a + b ∣ 2520` (cost `≤ @@T@@`). -/
def L1 : List (ℕ × ℕ) :=
  @@L1@@

/-- Stage 2: pairs with `a + b ∣ 360360`, `∤ 2520` (cost `≤ @@T@@`). -/
def L2 : List (ℕ × ℕ) :=
  @@L2@@

/-- Stage 3: greedy-chosen pairs followed by one dedicated pair per leftover number. -/
def L3 : List (ℕ × ℕ) :=
  @@L3@@

theorem okL1 : okPairs L1 2520 @@T@@ = true := by decide +kernel
theorem okL2 : okPairs L2 360360 @@T@@ = true := by decide +kernel

def stage3 (n : ℕ) : Bool := (L3.any fun p => wOK n p.1 p.2) || (Nat.ble n 1848 && knownL.contains n)

theorem stage3_sound {n : ℕ} (h : stage3 n = true) : n ∈ knownIdonealNumbers ∨ ¬ IsIdoneal n := by
  simp only [stage3, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    List.contains_eq_any_beq] at h
  rcases h with ⟨p, _, hp⟩ | ⟨_, m, hm, hmn⟩
  · exact Or.inr (not_idoneal_of_wOK hp)
  · left
    have : n = m := by simpa using hmn
    subst this
    exact knownL_sub _ hm

def chk (n : ℕ) : Bool := Nat.ble (n + 1) @@T@@ || Nat.ble (@@N@@ + 1) n || stage3 n

/-- One row of the big check: residue `r1 mod 2520`, then `j < 143`, `k < @@K@@`. -/
def rowOK (r1 : ℕ) : Bool :=
  killed L1 r1 ||
    (List.range 143).all fun j => killed L2 (r1 + 2520 * j) ||
      (List.range @@K@@).all fun k => chk (r1 + 2520 * j + 360360 * k)

/-- A chunk of `@@CH@@` consecutive rows (split so that each kernel call stays small). -/
def chunkOK (c : ℕ) : Bool := (List.range @@CH@@).all fun i => rowOK (@@CH@@ * c + i)

@@CHUNKS@@

theorem all_chunks (c : ℕ) (hc : c < @@NCH@@) : chunkOK c = true := by
  interval_cases c
@@DISPATCH@@

theorem rowOK_all {r : ℕ} (hr : r < 2520) : rowOK r = true := by
  have h := all_chunks (r / @@CH@@) (by omega)
  have := List.all_eq_true.mp h (r % @@CH@@) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  have e : @@CH@@ * (r / @@CH@@) + r % @@CH@@ = r := by omega
  rwa [e] at this

/-- Brute-force box of pairs for the small numbers. -/
def smallPairs : List (ℕ × ℕ) :=
  (List.range 14).flatMap fun a => (List.range 24).map fun b => (a, b)

def smallCheck : Bool :=
  (List.range @@T@@).all fun n =>
    Nat.beq n 0 || knownL.contains n || smallPairs.any fun p => wOK n p.1 p.2

theorem smallCheck_eq : smallCheck = true := by decide +kernel

theorem idoneal_mem_known_of_le_four_million {n : ℕ} (hle : n ≤ 4000000) (hn : IsIdoneal n) :
    n ∈ knownIdonealNumbers := by
  have hN : n ≤ @@N@@ := by omega
  by_cases hT : n < @@T@@
  · have h := List.all_eq_true.mp smallCheck_eq n (List.mem_range.mpr hT)
    simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_eq_any_beq,
      List.any_eq_true] at h
    rcases h with (h | ⟨m, hm, hmn⟩) | ⟨p, _, hp⟩
    · exact absurd hn.1 (by omega)
    · have : n = m := by simpa using hmn
      subst this
      exact knownL_sub _ hm
    · exact absurd hn (not_idoneal_of_wOK hp)
  · have hT' : @@T@@ ≤ n := by omega
    by_cases h1 : killed L1 (n % 2520) = true
    · exact absurd hn (not_idoneal_of_killed okL1 hT' h1)
    by_cases h2 : killed L2 (n % 360360) = true
    · exact absurd hn (not_idoneal_of_killed okL2 hT' h2)
    have hc := rowOK_all (Nat.mod_lt n (by norm_num : 0 < 2520))
    simp only [rowOK, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact absurd hc h1
    have hc := List.all_eq_true.mp hc (n / 2520 % 143) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · have e : n % 2520 + 2520 * (n / 2520 % 143) = n % 360360 := by omega
      rw [e] at hc
      exact absurd hc h2
    have hc := List.all_eq_true.mp hc (n / 360360) (List.mem_range.mpr (by omega))
    have e : n % 2520 + 2520 * (n / 2520 % 143) + 360360 * (n / 360360) = n := by omega
    rw [e] at hc
    simp only [chk, Bool.or_eq_true, Nat.ble_eq] at hc
    rcases hc with (hc | hc) | hc
    · omega
    · omega
    · rcases stage3_sound hc with h | h
      · exact h
      · exact absurd hn h

/-- Finite completeness up to the GRH cutoff `idonealCutoff = 1000000`. -/
theorem idoneal_mem_known_of_le_cutoff {n : ℕ} (hle : n ≤ idonealCutoff) (hn : IsIdoneal n) :
    n ∈ knownIdonealNumbers :=
  idoneal_mem_known_of_le_four_million (le_trans hle (by unfold idonealCutoff; norm_num)) hn

/-- Elementary inert-prime bridge: if `p` is an odd number `> 1` with `p * p ≤ n`,
`p ∤ n`, and `n` is idoneal, then `-n` is not a square mod `p`. -/
theorem idoneal_not_dvd_add_sq {n p : ℕ} (hn : IsIdoneal n) (hp_odd : p % 2 = 1)
    (hp_gt1 : 1 < p) (hp_sq : p * p ≤ n) (hp_ndvd : ¬ p ∣ n) :
    ∀ x : ℕ, ¬ (p ∣ n + x * x) := by
  intro x hx
  -- reduce x mod p
  have hpos : 0 < p := by omega
  obtain ⟨q, hq⟩ : ∃ q, x = p * q + x % p := ⟨x / p, (Nat.div_add_mod x p).symm⟩
  set r := x % p with hr
  have hrlt : r < p := Nat.mod_lt _ hpos
  have hxx : x * x = r * r + p * (p * q * q + 2 * q * r) := by rw [hq]; ring
  have hdr : p ∣ n + r * r := by
    have h1 : p ∣ (n + x * x) - p * (p * q * q + 2 * q * r) :=
      Nat.dvd_sub hx (Dvd.intro _ rfl)
    have h2 : (n + x * x) - p * (p * q * q + 2 * q * r) = n + r * r := by omega
    rwa [h2] at h1
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0] at hdr
    exact hp_ndvd (by simpa using hdr)
  -- choose a = min r (p - r)
  obtain ⟨a, ha0, ha2, hda⟩ : ∃ a, 0 < a ∧ 2 * a < p ∧ p ∣ n + a * a := by
    by_cases hcase : 2 * r < p
    · exact ⟨r, by omega, hcase, hdr⟩
    · obtain ⟨a, ha⟩ : ∃ a, p = a + r := ⟨p - r, by omega⟩
      obtain ⟨d, hd⟩ : ∃ d, r = a + d := ⟨r - a, by omega⟩
      refine ⟨a, by omega, by omega, ?_⟩
      have e : r * r = a * a + p * d := by
        have hp2 : p = 2 * a + d := by omega
        rw [hp2, hd]; ring
      have h1 : p ∣ (n + r * r) - p * d := Nat.dvd_sub hdr (Dvd.intro _ rfl)
      have h2 : (n + r * r) - p * d = n + a * a := by omega
      rwa [h2] at h1
  obtain ⟨m, hm⟩ := hda
  obtain ⟨b, hb⟩ : ∃ b, p = a + b := ⟨p - a, by omega⟩
  have hpm : p * p < p * m := by
    have : 0 < a * a := Nat.mul_pos ha0 ha0
    nlinarith
  have hpm' : p < m := Nat.lt_of_mul_lt_mul_left hpm
  obtain ⟨c, hc⟩ : ∃ c, m = a + c := ⟨m - a, by omega⟩
  apply hn.2
  refine ⟨a, b, c, ha0, by omega, by omega, ?_⟩
  rw [hb, hc] at hm
  nlinarith

/-- Legendre-symbol form of the inert-prime bridge: `-n` is a non-residue mod `p`. -/
theorem idoneal_legendreSym_neg_eq_neg_one {n p : ℕ} [Fact p.Prime] (hn : IsIdoneal n)
    (hp2 : p ≠ 2) (hp_sq : p * p ≤ n) (hp_ndvd : ¬ p ∣ n) :
    legendreSym p (-(n : ℤ)) = -1 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨y, hy⟩
  apply idoneal_not_dvd_add_sq hn hodd hp.one_lt hp_sq hp_ndvd y.val
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast at hy ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination -hy
end Idoneal
"""

K = N // M2 + 1
CH = 36
NCH = 2520 // CH
chunks = "\n".join(
    f"theorem chunk_{c} : chunkOK {c} = true := by decide +kernel" for c in range(NCH))
dispatch = "\n".join(f"  · exact chunk_{c}" for c in range(NCH))
tmpl = TEMPLATE
out = (tmpl.replace("@@N@@", str(N)).replace("@@T@@", str(T)).replace("@@K@@", str(K)).replace("@@CH@@", str(CH))
       .replace("@@NCH@@", str(NCH)).replace("@@CHUNKS@@", chunks).replace("@@DISPATCH@@", dispatch)
       .replace("@@L1@@", wrap(lst(L1))).replace("@@L2@@", wrap(lst(L2)))
       .replace("@@L3@@", wrap(lst(L3)))
       .replace("@@KNOWN@@", wrap(", ".join(map(str, KNOWN)))))
sys.stdout.write(out)
