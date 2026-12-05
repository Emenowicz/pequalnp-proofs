import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159939

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [4, 5]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159939

theorem PEqualNP.Outside.L_meta_159939 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062469745328310408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_159939.circ, PEqualNP.Outside.L_meta_159939.fan, ?_⟩
  decide
