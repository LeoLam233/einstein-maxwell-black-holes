import integration_tod3.SpinActualCompactPairedTailCancellation
import integration_tod3.SpinActualOneSidedPhysicalTransportPrice

/-! One true physical spinor on the original body: the absent reflected side
is exactly zero, both in the scalar switch and on the cutoff boundary. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory SpinClifford SpinRegularization PairedGeometry RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_one_compact_test_has_real_endwise_zero_difference
    {I : Type*} [Fintype I] [ChartedSpace SpaceModel M]
    (D : ActualSpinEndHeightCover M I)
    (F : ActualC30RMarkedSpinLift A) (τ t : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ)
    (ψK : IsCompact (F.sectionSupport ψ))
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (ts : restActualSpatialWrittenSmooth A t) (tR : ∀ x,0≤t x ∧ t x≤1)
    (E ZF : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (supply : ℝ) (τr : ∀ x,τ x=supply/(1+D.height x)^2)
    (endBound : ∀ i,∃ R C : ℝ,0≤C∧∀ x∈D.tail i,R≤D.depth i x→
      |E.pairing D.height x|≤C ∧ |ZF.pairing D.height x|≤C) :
    let v := F.markedPhysicalSpinRegularizer τ ψ
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let K := actualZeroSpatialDivergenceField A
    let W := actualPairedWrittenPhysicalSwitch v (fun _=>0) t
      (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
      (fun _=>contDiffOn_const) ts E ZF sym tr
    ∀ i ε,0<ε→∃ R : ℝ,∀ x∈D.tail i,R≤D.depth i x→
      |actualPhysicalPairedCutoffBoundary W J K D.height x|≤ε := by
  intro v J K W i ε e
  obtain ⟨R₀,hR₀⟩ := (ψK.image D.height_smooth.continuous).bddAbove
  obtain ⟨R₁,C,C₀,H⟩ := endBound i
  let a := (3*C)*supply
  let R := max 3 (max (R₀+1) (max R₁ (a/ε+1)))
  refine ⟨R,fun x hx hxR=>?_⟩
  let s := D.height x
  have h3 : 3≤D.depth i x := (le_max_left _ _).trans hxR
  have hs : D.height x=D.depth i x := by
    rw [D.height_on_end i hx,actual_spin_depth_profile_far _ (by linarith only [h3])]
  have h0 : R₀+1≤s := by
    change R₀+1≤D.height x
    rw [hs]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hxR)
  have h1 : R₁≤D.depth i x := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hxR))
  have h2 : a/ε+1≤s := by
    change a/ε+1≤D.height x
    rw [hs]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hxR))
  have foff : x∉F.sectionSupport ψ := fun hx=>by
    have z := hR₀ (show D.height x∈D.height '' F.sectionSupport ψ from ⟨x,hx,rfl⟩)
    change s≤R₀ at z
    linarith only [h0,z]
  have j0 : J.pairing D.height x=0 := by
    unfold RestActualSpatialDivergenceField.pairing
    change (fderiv ℝ (D.height ∘ (A.chart x).symm) (A.chart x x)) (F.markedSpinEnergyVector τ ψ x (A.chart x x))=0
    rw [F.actual_markedEnergyVector_zero_off_physical_spin_support τ ψ Ψ (A.memSource x) foff,map_zero]
  have k0 : K.pairing D.height x=0 := by
    unfold RestActualSpatialDivergenceField.pairing
    change (fderiv ℝ (D.height ∘ (A.chart x).symm) (A.chart x x)) 0=0
    exact map_zero _
  have ψ0 : ψ x=F.realZero x := not_ne_iff.mp (fun ne=>foff (subset_closure ne))
  have v2 : (v x)^2=τ x := by
    unfold v ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer
    rw [ψ0,F.squaredNorm_realZero,source_f_square,zero_add,Real.sqrt_sq (τ₀ x).le]
  have rr := actual_paired_physical_height_scalar_read_in_native_coordinates v (fun _=>0) t D.height
    (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
    (fun _=>contDiffOn_const) ts E ZF sym tr x
  change W.cutoffDerivativePairing D.height x=
    pairedNormalFlux ((v x)^2) ((0:ℝ)^2) (t x) (E.pairing D.height x) (ZF.pairing D.height x) at rr
  unfold actualPhysicalPairedCutoffBoundary
  rw [j0,k0,add_zero,sub_zero,rr,v2,zero_pow (by decide : (2:ℕ)≠0)]
  have Hx := H x hx h1
  refine (actual_scalar_paired_small_tail_current_price _ _ _ _ _ C (τ₀ x).le le_rfl
    (tR x).1 (tR x).2 Hx.1 Hx.2).trans ?_
  rw [add_zero,τr,←mul_div_assoc]
  change a/(1+s)^2≤ε
  have S₀ := D.height_nonnegative x
  change 0≤s at S₀
  have Spos : 0<1+s := by linarith only [S₀]
  have hsmall : a/ε≤(1+s)^2 := by nlinarith only [h2,S₀,sq_nonneg s]
  exact (div_le_iff₀ (sq_pos_of_pos Spos)).mpr ((div_le_iff₀ e).mp hsmall |>.trans_eq (mul_comm _ _))

#print axioms actual_marked_one_compact_test_has_real_endwise_zero_difference
end
end EMClassification.Tod3.SpinEnd