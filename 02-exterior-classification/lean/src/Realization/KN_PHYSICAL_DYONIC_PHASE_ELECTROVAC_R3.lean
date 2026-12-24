import integration_tod3.StationaryActualLocalPhysicalOutput
import TOD4_ACTUAL_DUAL_STRESS_INVARIANCE_R2

/-! The duality rotation restores the physical electric and magnetic
charges without changing the real metric or field equations. The
cancellation is in the original real stress of the same complex pencil. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_native_unit_complex_phase_preserves_source
    (G:R4) (P:Two) (q:ℂ) (Q:Complex.normSq q=1) (i j:Ix) :
    sourcePair G (scaleForm q P) (scaleForm q P) i j=sourcePair G P P i j := by
  have p : q*star q=1 := by
    calc
      _=(Complex.normSq q:ℂ) := Complex.mul_conj q
      _=1 := by rw [Q];norm_num
  unfold sourcePair scaleForm
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have S : (q*P i a)*star (q*P j b)=P i a*star (P j b) := by
    rw [star_mul]
    calc
      _=(q*star q)*(P i a*star (P j b)) := by ring
      _=_ := by rw [p,one_mul]
  rw [S]

theorem kn_native_unit_complex_phase_preserves_true_electrovac
    (g:Cov2) (P:SpaceTimeModel→Two) (x:SpaceTimeModel) (J:R4)
    (J0:IsUnit J.det) (G:g x=J.transpose*ηLorentzFour*J) (g0:IsUnit (g x).det)
    (alt:skew (P x)) (d:∀ i j,DifferentiableAt ℝ (fun z=>P z i j) x)
    (C:dTwo (dChartTwo P x)=0) (D:∀ᶠ y in 𝓝 x,IsWrittenSelfDual g P y)
    (H:EinsteinMaxwellAt g (readRealTwo P) x)
    (q:ℂ) (q1:Complex.normSq q=1) :
    EinsteinMaxwellAt g (readRealTwo (fun z=>scaleForm q (P z))) x := by
  let Q := fun z=>scaleForm q (P z)
  have A : skew (Q x) := by
    intro i j
    unfold Q scaleForm
    rw [alt i j,mul_neg]
  have E : ∀ᶠ y in 𝓝 x,IsWrittenSelfDual g Q y :=
    D.mono fun y hy=>actual_writtenSelfDual_complex_scale g P (fun _=>q) y hy
  have C0 : dTwo (dChartTwo Q x)=0 := actual_const_scale_complex_closed P q x d C
  have D0 (i j:Ix) : DifferentiableAt ℝ (fun z=>Q z i j) x :=
    (differentiableAt_const _).mul (d i j)
  obtain ⟨C1,C2⟩ := actual_readReal_Maxwell_from_dual_closed g Q x D0 C0 E
  refine ⟨?_,C1,C2⟩
  intro i j
  have hP := actual_twoFieldSource_same_physical g P P x J J0 G g0 alt alt D.self_of_nhds D.self_of_nhds i j
  have hQ := actual_twoFieldSource_same_physical g Q Q x J J0 G g0 A A E.self_of_nhds E.self_of_nhds i j
  let Ginv : R4 := @Inv.inv R4 Matrix.inv (g x)
  have K := kn_native_unit_complex_phase_preserves_source Ginv (P x) q q1 i j
  rw [actualTwoFieldSource_reads] at hP hQ
  change sourcePair Ginv (Q x) (Q x) i j=sourcePair Ginv (P x) (P x) i j at K
  rw [K] at hQ
  linarith only [H.1 i j,hP,hQ]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_native_unit_complex_phase_preserves_source
#print axioms EMClassification.KNConverse.kn_native_unit_complex_phase_preserves_true_electrovac
