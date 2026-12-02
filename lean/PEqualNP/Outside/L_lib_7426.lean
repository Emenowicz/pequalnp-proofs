import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7426

def AM : Fin 12 → ℕ := ![78, 149, 291, 113, 170, 284, 649, 1106, 3620, 2368, 2432, 1792]

def A (u v : Fin 12) : Bool := (AM u).testBit v.val

theorem tri3 : ∀ a b c : ZMod 3, a ≠ b → b ≠ c → a ≠ c → a + b + c = 0 := by decide

theorem fin6 : ∀ a b c d e f : ZMod 3, ¬ (a ≠ b ∧ a + b + c = 0 ∧ d ≠ a ∧ d ≠ c ∧ e ≠ b ∧ e ≠ c ∧
    f ≠ c ∧ f ≠ d ∧ f ≠ e) := by decide

def k0 : Fin 12 → ZMod 3 := ![0, 1, 2, 1, 2, 0, 2, 0, 1, 0, 0, 2]
def k1 : Fin 12 → ZMod 3 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2]

theorem hk0 : ∀ a b c : Fin 12, A a b = true → A b c = true → A a c = true →
    k0 a + k0 b + k0 c = 0 := by decide
theorem hk1 : ∀ a b c : Fin 12, A a b = true → A b c = true → A a c = true →
    k1 a + k1 b + k1 c = 0 := by decide
theorem sep : ∀ u v : Fin 12, A u v = true → k0 u = k0 v → k1 u ≠ k1 v := by decide

def BM : Fin 12 → ℕ := ![68, 132, 258, 96, 160, 272, 8, 16, 2080, 2048, 2048, 1536]

theorem hB : ∀ v u w : Fin 12, A v u = true → A v w = true → A u w = true →
    (BM v).testBit u.val ≠ (BM v).testBit w.val := by decide

end PEqualNP.Outside.L_lib_7426

open PEqualNP.Outside.L_lib_7426 in
theorem PEqualNP.Outside.L_lib_7426 : (let E12 : Finset (Fin 12 × Fin 12) :=
  {(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5),
   (0, 3), (0, 6), (3, 6), (1, 4), (1, 7), (4, 7),
   (2, 5), (2, 8), (5, 8), (6, 7),
   (6, 9), (8, 9), (7, 10), (8, 10), (8, 11), (9, 11), (10, 11)}
let adj : Fin 12 → Fin 12 → Prop := fun u v => (u, v) ∈ E12 ∨ (v, u) ∈ E12
(¬ ∃ c : Fin 12 → ZMod 3, ∀ u v : Fin 12, adj u v → c u ≠ c v) ∧
(∀ u v : Fin 12, adj u v →
  ∃ x : Fin 12 → ZMod 3,
    (∀ a b c : Fin 12, adj a b → adj b c → adj a c → x a + x b + x c = 0) ∧
    x u ≠ x v) ∧
(∀ v : Fin 12, ∃ b : Fin 12 → Bool,
  ∀ u w : Fin 12, adj v u → adj v w → adj u w → b u ≠ b w)) := by
  intro E12 adj
  have hadj : ∀ u v : Fin 12, adj u v ↔ A u v = true := by
    simp only [adj, E12]
    decide
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have e : ∀ u v : Fin 12, A u v = true → c u ≠ c v := fun u v h => hc u v ((hadj u v).2 h)
    have h0 := tri3 (c 0) (c 1) (c 2) (e 0 1 (by decide)) (e 1 2 (by decide)) (e 0 2 (by decide))
    have h1 := tri3 (c 3) (c 4) (c 5) (e 3 4 (by decide)) (e 4 5 (by decide)) (e 3 5 (by decide))
    have h2 := tri3 (c 0) (c 3) (c 6) (e 0 3 (by decide)) (e 3 6 (by decide)) (e 0 6 (by decide))
    have h3 := tri3 (c 1) (c 4) (c 7) (e 1 4 (by decide)) (e 4 7 (by decide)) (e 1 7 (by decide))
    have h4 := tri3 (c 2) (c 5) (c 8) (e 2 5 (by decide)) (e 5 8 (by decide)) (e 2 8 (by decide))
    have h678 : c 6 + c 7 + c 8 = 0 := by linear_combination -h0 - h1 + h2 + h3 + h4
    exact fin6 (c 6) (c 7) (c 8) (c 9) (c 10) (c 11) ⟨e 6 7 (by decide), h678,
      e 9 6 (by decide), e 9 8 (by decide), e 10 7 (by decide), e 10 8 (by decide),
      e 11 8 (by decide), e 11 9 (by decide), e 11 10 (by decide)⟩
  · intro u v huv
    have h' := (hadj u v).1 huv
    by_cases h : k0 u = k0 v
    · exact ⟨k1, fun a b c hab hbc hac =>
        hk1 a b c ((hadj a b).1 hab) ((hadj b c).1 hbc) ((hadj a c).1 hac), sep u v h' h⟩
    · exact ⟨k0, fun a b c hab hbc hac =>
        hk0 a b c ((hadj a b).1 hab) ((hadj b c).1 hbc) ((hadj a c).1 hac), h⟩
  · intro v
    exact ⟨fun u => (BM v).testBit u.val, fun u w h1 h2 h3 =>
      hB v u w ((hadj v u).1 h1) ((hadj v w).1 h2) ((hadj u w).1 h3)⟩
