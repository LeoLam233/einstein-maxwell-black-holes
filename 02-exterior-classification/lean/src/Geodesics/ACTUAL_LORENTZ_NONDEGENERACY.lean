import STATIONARY_FUTURE_CORE_R2
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Nondegeneracy of the physical metric at any actual point. Reverse
the sign of the time coordinate of the proposed kernel vector in its
original Lorentz frame; testing against that vector gives a sum of
nonnegative coordinate squares. -/
theorem actualLorentz_nondegenerate
    (g : MetricField M) (hg : LorentzSignature g) (p : M) (v : TVec p)
    (hv : ∀ u : TVec p, g p u v = 0) : v = 0 := by
  obtain ⟨A,hA⟩ := hg p
  let z : SpaceTimeModel :=
    WithLp.toLp 2 (fun i : Fin 4 => if i = 0 then -(A v i) else A v i)
  let u := A.symm z
  have hu : A u = z := A.apply_symm_apply z
  have hu0 : A u 0 = -(A v 0) := by
    rw [hu]
    change (if (0 : Fin 4) = 0 then -(A v 0) else A v 0) = _
    simp
  have hus (i : Fin 3) : A u i.succ = A v i.succ := by
    rw [hu]
    change (if i.succ = 0 then -(A v i.succ) else A v i.succ) = _
    simp [Fin.succ_ne_zero]
  have hs : 0 = (A v 0)^2 + ∑ i : Fin 3, (A v i.succ)^2 := by
    calc
      0 = g p u v := (hv u).symm
      _ = _ := by rw [hA u v,hu0]; simp_rw [hus,pow_two]; ring
  have hs0 : 0 ≤ ∑ i : Fin 3, (A v i.succ)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : A v 0 = 0 := by nlinarith only [hs,hs0,sq_nonneg (A v 0)]
  have hsucc (i : Fin 3) : A v i.succ = 0 := by
    have hi : (A v i.succ)^2 ≤ ∑ j : Fin 3, (A v j.succ)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (A v j.succ)) (Finset.mem_univ i)
    nlinarith only [hs,hi,sq_nonneg (A v 0),sq_nonneg (A v i.succ)]
  apply A.injective
  rw [map_zero]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hz
  · exact hsucc j

end EMClassification

#print axioms EMClassification.actualLorentz_nondegenerate
