import TOD2_WEDGE_TEMPORAL_SUPREMUM_QUANTITATIVE_R3
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The bounded genuine path-length supremum has enough
regularity for smoothing. Only nonconstant paths need an endpoint
perturbation; constant paths are handled by the original open bonus. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory WedgeEdge
open scoped Topology
noncomputable section

theorem actualS1_temporal_path_value_lowerSemicontinuous
    {X : Type*} [TopologicalSpace X]
    (P : TemporalPathLengthSystem X) (A : Set X) (Ao : IsOpen A)
    (C : ℝ) (C0 : 0≤C)
    (robust : ∀ a x u,P.path a x u→(a≠x∨u≠0)→
      ∀ d<u,∀ᶠ y in 𝓝 x,∃ v,P.path a y v ∧ d<v) :
    LowerSemicontinuous (temporalValue P A C) := by
  classical
  intro x d D
  have N := temporal_value_well_bounded P A C C0 x
  change d < sSup (temporalValueSet P A C x) at D
  obtain ⟨w,⟨a,u,U,R⟩,W⟩ := (lt_csSup_iff N.2 N.1).mp D
  let bonus := fun a : X=>if a∈A then C else 0
  have v_le (a y : X) (v : ℝ) (V : P.path a y v) :
      v+bonus a≤temporalValue P A C y :=
    le_csSup (temporal_value_well_bounded P A C C0 y).2 ⟨a,v,V,rfl⟩
  by_cases Q : a≠x∨u≠0
  · have E : d-bonus a<u := by
      change w=u+bonus a at R
      linarith only [R,W]
    filter_upwards [robust a x u U Q (d-bonus a) E] with y Y
    obtain ⟨v,V,H⟩ := Y
    exact lt_of_lt_of_le (by linarith only [H]) (v_le a y v V)
  · have ax : a=x := by by_contra N'; exact Q (Or.inl N')
    have uZ : u=0 := by by_contra N'; exact Q (Or.inr N')
    have E : d<bonus x := by
      change w=u+bonus a at R
      rw [ax,uZ,zero_add] at R
      rwa [←R]
    by_cases H : x∈A
    · have dc : d<C := by simpa [bonus,H] using E
      filter_upwards [Ao.eventually_mem H] with y Y
      have L := v_le y y 0 (P.reflect y)
      simp only [zero_add,bonus,ite_eq_left Y] at L
      exact dc.trans_le L
    · have dz : d<0 := by simpa [bonus,H] using E
      exact Eventually.of_forall (fun y=>dz.trans_le
        ((le_add_of_nonneg_right (show 0≤bonus y by by_cases T : y∈A <;> simp [bonus,T,C0])).trans
          (v_le y y 0 (P.reflect y))))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_temporal_path_value_lowerSemicontinuous