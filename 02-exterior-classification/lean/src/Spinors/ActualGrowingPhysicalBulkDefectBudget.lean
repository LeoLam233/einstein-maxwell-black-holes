import integration_tod3.SpinActualMarkedPhysicalExhaustion
import integration_tod3.SpinActualEveryEndHeightBoundary
import integration_tod3.SpinActualGrowingCorePairedRigidity
import integration_tod3.SpinActualPairedPhysicalTransportPrice

/-! Exhaustion of the growing tests on the same marked manifold:
source L¹ plus the already subtracted rim current gives both true
transport and the geometric defect on each actual compact core.
The normalized amplitude costs no new bulk estimate. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory SpinClifford RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff BigOperators Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_growing_bulk_exhaustion_pays_same_transport_and_normalized_defect
    {I : Type*} [Fintype I] [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M]
    [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
    (D : ActualSpinEndHeightCover M I)
    (W : ActualWrittenSwitchedField A) (J K : RestActualSpatialDivergenceField A)
    (src : M→ℝ) (srcI : Integrable src A.volume)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (V : ℝ) (endVolume : ∀ (i : I) (j : ℕ),
      A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (j:ℝ) ((j:ℝ)+1)}≤ENNReal.ofReal V)
    (ends : ∀ i ε,0<ε→∃ R : ℝ,∀ x∈D.tail i,R≤D.depth i x→
      |actualPhysicalPairedCutoffBoundary W J K D.height x|≤ε)
    (S : M→ActualPairSlot) (transport v w q : M→ℝ)
    (tm : AEStronglyMeasurable transport A.volume)
    (U : Set M) (Um : MeasurableSet U)
    (dm : AEStronglyMeasurable (fun x=>defectQuadratic (S x)*(q x)^2) (A.volume.restrict U))
    (C : ℝ) (C₀ : 0≤C) (Cbound : ∀ x∈U,195*commonDefectWeight (S x)≤C)
    (qBound : ∀ x∈U,(q x)^2≤(v x)^2)
    (price : ∀ x,let bulk := actualPhysicalPairedBulk W J K src x
      0≤transport x ∧ transport x≤150*bulk ∧
      ((v x)^2+(w x)^2)*defectQuadratic (S x)≤
        (195*commonDefectWeight (S x))*bulk) :
    let bulk := actualPhysicalPairedBulk W J K src
    let defect := fun x=>defectQuadratic (S x)*(q x)^2
    Integrable bulk A.volume ∧ Integrable transport A.volume ∧ IntegrableOn defect U A.volume ∧
    (∫ x,bulk x ∂A.volume)≤∫ x,|src x| ∂A.volume ∧
    (∫ x,transport x ∂A.volume)≤150*(∫ x,|src x| ∂A.volume) ∧
    (∫ x in U,defect x ∂A.volume)≤C*(∫ x,|src x| ∂A.volume) := by
  intro bulk defect
  have bulk₀ (x : M) : 0≤bulk x := by linarith only [(price x).1,(price x).2.1]
  have ends0 := actual_paired_boundary_from_real_endwise_cancellations D W J K compatible V endVolume ends
  obtain ⟨bi,bp⟩ := actual_marked_physical_nonnegative_spin_bulk_after_exhaustion D W J K src srcI
    compatible pos bulk₀ ends0
  have trI : Integrable transport A.volume := (bi.const_mul 150).mono' tm
    (Eventually.of_forall fun x=>by
      rw [Real.norm_of_nonneg (price x).1]
      exact (price x).2.1)
  have trBound := integral_mono trI (bi.const_mul 150) (fun x=>(price x).2.1)
  rw [integral_const_mul] at trBound
  have dn (x : M) : 0≤defectQuadratic (S x) := by
    unfold defectQuadratic
    exact add_nonneg (add_nonneg (add_nonneg (S x).K_nonneg (norm_sq3_nonneg (S x).E₁))
      (norm_sq3_nonneg (S x).B₁)) (norm_sq3_nonneg (S x).c)
  have df₀ (x : M) : 0≤defect x := mul_nonneg (dn x) (sq_nonneg _)
  have dfB (x : M) (hx : x∈U) : defect x≤C*bulk x := by
    calc
      _≤((v x)^2+(w x)^2)*defectQuadratic (S x) := by
        rw [show defect x=(q x)^2*defectQuadratic (S x) from mul_comm _ _]
        exact mul_le_mul_of_nonneg_right ((qBound x hx).trans (le_add_of_nonneg_right (sq_nonneg _))) (dn x)
      _≤_ := (price x).2.2.trans (mul_le_mul_of_nonneg_right (Cbound x hx) (bulk₀ x))
  have Ci := (bi.const_mul C).integrableOn (s:=U)
  have DI : IntegrableOn defect U A.volume :=
    Ci.mono' dm ((ae_restrict_mem Um).mono fun x hx=>by
      rw [Real.norm_of_nonneg (df₀ x)]
      exact dfB x hx)
  have db := integral_mono_ae DI Ci ((ae_restrict_mem Um).mono dfB)
  rw [integral_const_mul] at db
  have UU := setIntegral_le_integral (s:=U) bi (Eventually.of_forall bulk₀)
  exact ⟨bi,trI,DI,bp,trBound.trans (mul_le_mul_of_nonneg_left bp (by norm_num)),
    db.trans (mul_le_mul_of_nonneg_left (UU.trans bp) C₀)⟩

theorem actual_paired_common_coercive_weight_physical_continuity
    {X : Type*} [TopologicalSpace X] (S : X→ActualPairSlot)
    (A : Continuous (fun x=>(S x).a)) (J : Continuous (fun x=>(S x).j))
    (P : Continuous (fun x=>(S x).p)) (N : Continuous (fun x=>(S x).n)) :
    Continuous (fun x=>commonDefectWeight (S x)) := by
  have δ : Continuous (fun x=>(S x).δ) :=
    (P.add_const 2).inv₀ (fun x=>(by linarith only [(S x).denominator] : 0<(S x).p+2).ne')
  have r : Continuous (fun x=>(S x).r) :=
    Real.continuous_sqrt.comp ((A.pow 2).add (J.pow 2))
  have σ : Continuous (fun x=>(S x).σ) := N.mul δ
  have t : Continuous (fun x=>(S x).t) := continuous_const.mul σ
  have rho : Continuous (fun x=>(S x).ρ) := continuous_const.sub δ
  have Rp : ∀ x,1+(S x).r^2≠0 := fun x=>(by positivity : 0<1+(S x).r^2).ne'
  have T (z : X→ℝ) (zc : Continuous z) (Z : ∀ x,(S x).t≤z x ∧ z x≤1) :
      Continuous (fun x=>defectWeight (S x) (z x)) := by
    have az : Continuous (fun x=>Az (S x).σ (z x)) := continuous_const.add (σ.mul zc)
    have dz : Continuous (fun x=>Dz (S x).r (S x).δ (S x).σ (z x)) := by
      unfold Dz
      exact ((continuous_const.add (r.pow 2)).mul ((((continuous_const.mul rho).sub (rho.pow 2)).sub
        (continuous_const.mul (σ.pow 2))).add (((continuous_const.mul rho).mul σ).mul zc))).sub
        ((r.pow 2).mul (az.pow 2))
    have dpos (x : X) : Dz (S x).r (S x).δ (S x).σ (z x)≠0 :=
      ((S x).same_fields_last_square_positive (Z x).1 (Z x).2).ne'
    have B : Continuous (fun x=>1+(S x).r^2) := continuous_const.add (r.pow 2)
    have F : Continuous (fun x=>squareShift (S x) (z x)) := ((r.mul az).div B Rp).sub (r.mul δ)
    unfold defectWeight
    exact (continuous_const.add (continuous_const.div B Rp)).add
      ((((continuous_const.mul (F.pow 2)).add (continuous_const.mul (δ.pow 2))).mul B).div dz dpos)
  have ht (x : X) : (S x).t≤1 :=
    (actual_physical_slot_threshold_below_one (S x)).2.trans (by norm_num : (4:ℝ)/5≤1)
  exact (T _ t (fun x=>⟨le_rfl,ht x⟩)).add (T _ continuous_const (fun x=>⟨ht x,le_rfl⟩))

#print axioms actual_growing_bulk_exhaustion_pays_same_transport_and_normalized_defect
#print axioms actual_paired_common_coercive_weight_physical_continuity
end
end EMClassification.Tod3.SpinEnd