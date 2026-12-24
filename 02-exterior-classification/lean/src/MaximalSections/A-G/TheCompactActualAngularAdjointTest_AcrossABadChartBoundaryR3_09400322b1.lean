import C30RTod5TheActualAngularAdjointTestIsTheSameWeakGalerkinsPhysicalEnergy
import C30RTod5EveryActualCompactCoordinateTestExtendsByZeroToOneOriginalSmoothAngularScalarAndOnlyItsOwnPhysicalSupport

namespace EMClassification.Tod4
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff BigOperators
open Tod3.Recovery
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E₂" => LabelPlane
local notation "∂" => c30rTod5EuclideanAngularDerivative

theorem c30rTod5_the_whole_adjoint_angular_test_is_smooth_and_has_no_support_beyond_its_true_compact_test
    (a:Fin 2→Fin 2→E₂→ℝ)(b:Fin 2→E₂→ℝ)
    (as:∀i j,ContDiff ℝ ∞ (a i j))(bs:∀i,ContDiff ℝ ∞ (b i))
    (p:E₂→ℝ)(ps:ContDiff ℝ ∞ p) :
    let J:=c30rTod5EuclideanAngularWeakOperator a b p
    ContDiff ℝ ∞ J ∧ tsupport J⊆tsupport p := by
  classical
  intro J
  have M(f:E₂→ℝ)(h:ContDiff ℝ ∞ f)(i:Fin 2):ContDiff ℝ ∞ (∂ i f):=
    ((h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const)
  have jx:ContDiff ℝ ∞ J:=by
    unfold J c30rTod5EuclideanAngularWeakOperator
    exact (ContDiff.sum fun i _=>ContDiff.sum fun k _=>M _ ((as i k).mul (M p ps k)) i).sub
      (ContDiff.sum fun i _=>(M p ps i).mul (bs i))
  refine ⟨jx,closure_minimal ?_ isClosed_closure⟩
  intro z zs
  by_contra h
  have R(i k:Fin 2):∂ i (fun z=>a i k z * ∂ k p z) z=0:=by
    have germ:(fun z=>a i k z*∂ k p z)=ᶠ[𝓝 z]fun _=>0:=by
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem h] with x X
      have hz:=c30rTod5_the_actual_coordinate_test_differential_is_zero_away_from_its_true_written_support p x X
      rw [c30rTod5EuclideanAngularDerivative,hz,ContinuousLinearMap.zero_apply,mul_zero]
    change fderiv ℝ (fun z=>a i k z*∂ k p z) z (knActualAngularAxis i)=0
    rw [germ.fderiv_eq (𝕜:=ℝ)]
    simp
  have P(i:Fin 2):∂ i p z=0:=by
    rw [c30rTod5EuclideanAngularDerivative,
      c30rTod5_the_actual_coordinate_test_differential_is_zero_away_from_its_true_written_support p z h]
    rfl
  exact zs (by simp [J,c30rTod5EuclideanAngularWeakOperator,R,P])

/-- Integration by parts for an arbitrary original local reader, using
the unchanged trial near the actual compact test. There is no global
extension of the uncut trial across an artificial coordinate edge. -/
theorem c30rTod5_the_same_written_adjoint_test_transposes_the_original_local_gradient_and_drift_on_its_actual_compact_support
    (a:Fin 2→Fin 2→E₂→ℝ)(b:Fin 2→E₂→ℝ)
    (as:∀i j,ContDiff ℝ ∞ (a i j))(bs:∀i,ContDiff ℝ ∞ (b i))
    (O:Set E₂)(oo:IsOpen O)
    (u g p:E₂→ℝ)(gS:ContDiff ℝ ∞ g)(same:EqOn g u O)
    (ps:ContDiff ℝ ∞ p)(pk:HasCompactSupport p)(pt:tsupport p⊆O):
    (∫ z in O,c30rTod5EuclideanAngularWeakOperator a b p z*u z)=
      -(∫ z in O,(∑ i,∑ j,∂ i u z*(a i j z*∂ j p z))+
                    ∑ i,∂ i p z*(b i z*u z)) := by
  classical
  let D:=c30rTod5EuclideanAngularWeakOperator a b p
  let E:=fun (v:E₂→ℝ) z=>(∑ i:Fin 2,∑ j:Fin 2,∂ i v z*(a i j z*∂ j p z))+
    ∑ i:Fin 2,∂ i p z*(b i z*v z)
  have Doff(z:E₂)(Z:z∉O):D z=0:=by
    have t:= (c30rTod5_the_whole_adjoint_angular_test_is_smooth_and_has_no_support_beyond_its_true_compact_test a b as bs p ps).2
    exact image_eq_zero_of_notMem_tsupport (fun hz=>Z (pt (t hz)))
  have Eoff(z:E₂)(Z:z∉O):E g z=0:=by
    have h:=c30rTod5_the_actual_coordinate_test_differential_is_zero_away_from_its_true_written_support p z (fun h=>Z (pt h))
    simp [E,c30rTod5EuclideanAngularDerivative,h]
  have dEq(z:E₂)(Z:z∈O)(i:Fin 2):∂ i g z=∂ i u z:=by
    have e:g=ᶠ[𝓝 z]u:=(oo.eventually_mem Z).mono same
    unfold c30rTod5EuclideanAngularDerivative
    rw [e.fderiv_eq (𝕜:=ℝ)]
  have L:O.indicator (fun z=>D z*u z)=(fun z=>D z*g z):=by
    funext z
    by_cases Z:z∈O
    · rw [indicator_of_mem Z,same Z]
    · rw [indicator_of_notMem Z,Doff z Z,zero_mul]
  have R:O.indicator (E u)=E g:=by
    funext z
    by_cases Z:z∈O
    · rw [indicator_of_mem Z]
      simp only [E,dEq z Z,same Z]
    · rw [indicator_of_notMem Z,Eoff z Z]
  change (∫ z in O,D z*u z)= -(∫ z in O,E u z)
  rw [←integral_indicator oo.measurableSet,←integral_indicator oo.measurableSet,L,R]
  exact c30rTod5_the_same_physical_compact_angular_test_transposes_its_actual_energy_for_the_original_weak_density a b as bs g p gS ps pk

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_whole_adjoint_angular_test_is_smooth_and_has_no_support_beyond_its_true_compact_test
#print axioms EMClassification.Tod4.c30rTod5_the_same_written_adjoint_test_transposes_the_original_local_gradient_and_drift_on_its_actual_compact_support