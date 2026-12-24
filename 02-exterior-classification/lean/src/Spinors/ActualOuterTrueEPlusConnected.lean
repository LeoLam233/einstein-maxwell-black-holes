import integration_tod3.SpinActualOuterSameRadialDerivative
import integration_tod3.SpinActualMarkedPolarRayProduction

/-! The weak signed E_+ lower bound on the original graph end follows
from the exact physical Maxwell-potential rows and true h-frame.
These are the same E,Z consumed by the marked weighted-ray proof. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix MeasureTheory Tod4 SpinClifford RestHarmonic RestNewton SwitchedFlux PairedGeometry
open scoped Topology BigOperators Matrix ContDiff Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_outer_true_marked_EPlus_weak_radial_limit
    {I : Type*} {l : Filter I} (p : M) (x θ : I→SpaceModel) (r : I→ℝ)
    (S : I→ActualPairSlot) (E X : I→V3) (b : I→ℝ)
    (P B a j : SpaceModel→ℝ) (ES Z : RestActualSpatialDivergenceField A)
    (data : ∀ᶠ k in l,0<r k ∧ x k∈(A.chart p).target ∧ 0<(S k).n ∧
      (∀ i j,A.metric p (x k) i j=A.metric p (x k) j i) ∧
      (∀ V : V3,V≠0→0<spinPhysicalQuadratic (A.metric p (x k)) V) ∧
      (ES.vector p (x k)).ofLp=(actualSpinFrame (A.metric p (x k))).mulVec (EStar (S k) (E k) (b k)) ∧
      (Z.vector p (x k)).ofLp=(actualSpinFrame (A.metric p (x k))).mulVec (cross3 (X k) (S k).c))
    (rows : ∀ᶠ k in l,actualNativeFrameD (A.metric p) P (x k)=
       (S k).n • E k-cross3 (X k) (S k).magnetic ∧
      actualNativeFrameD (A.metric p) B (x k)=(-(S k).n) • (S k).magnetic-cross3 (X k) (E k) ∧
      actualNativeFrameD (A.metric p) a (x k)=(S k).n • (S k).E₁-cross3 (X k) (S k).B₁ ∧
      actualNativeFrameD (A.metric p) j (x k)=(-(S k).n) • (S k).B₁-cross3 (X k) (S k).E₁)
    (h : Tendsto (fun k=>r k^2 • A.metric p (x k)) l (𝓝 1))
    (N : Tendsto (fun k=>r k/(S k).n) l (𝓝 1))
    (xsmall : Tendsto (fun k=>sq3 ((S k).n⁻¹ • X k)) l (𝓝 0))
    (pprice : ∀ i,Tendsto (fun k=>graphDir (endUnitAxis i) P (x k)-(θ k) i) l (𝓝 0))
    (bsmall : ∀ i,Tendsto (fun k=>graphDir (endUnitAxis i) B (x k)) l (𝓝 0))
    (asmall : ∀ i,Tendsto (fun k=>graphDir (endUnitAxis i) a (x k)) l (𝓝 0))
    (jsmall : ∀ i,Tendsto (fun k=>graphDir (endUnitAxis i) j (x k)) l (𝓝 0))
    (θB : ∀ᶠ k in l,∀ i,|(θ k) i|≤1)
    (θS : ∀ᶠ k in l,sq3 (θ k).ofLp=1)
    (aLim jLim : ℝ) (aL : Tendsto (fun k=>(S k).a) l (𝓝 aLim))
    (jL : Tendsto (fun k=>(S k).j) l (𝓝 jLim))
    (bm : Tendsto (fun k=>b k/(S k).m) l (𝓝 0)) :
    Tendsto (fun k=>actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus ES Z p)
      (x k) (r k • θ k)) l (𝓝 2) := by
  let H := fun k=>A.metric p (x k)
  let n := fun k=>(S k).n
  let D := fun f k i=>graphDir (endUnitAxis i) f (x k)
  let Dn := fun f k=>actualNativeFrameD (A.metric p) f (x k)
  let W := fun k=>(actualSpinCoframe (H k)).mulVec (r k • (θ k).ofLp)
  have metric : ∀ᶠ k in l,0<r k ∧ IsUnit (H k).det ∧ (∀ i j,H k i j=H k j i) ∧
      (∀ v : V3,v≠0→0<spinPhysicalQuadratic (H k) v) :=
    data.mono fun k d=>⟨d.1,isUnit_iff_ne_zero.mpr (A.metricPositive p (x k) d.2.1).ne',
      d.2.2.2.1,d.2.2.2.2.1⟩
  have nat (f : SpaceModel→ℝ) (k : I) :
      Dn f k=(actualSpinFrame (H k)).transpose.mulVec (D f k) := rfl
  have CB : ∀ᶠ k in l,∀ i,|D P k i|≤2 := by
    have Q : ∀ᶠ k in l,∀ i,|D P k i-(θ k) i|≤1 := by
      rw [Filter.eventually_all]
      intro i
      have T := continuous_abs.continuousAt.tendsto.comp (pprice i)
      simp only [abs_zero] at T
      exact T.eventually_le_const (by norm_num : (0:ℝ)<1)
    filter_upwards [Q,θB] with k q obs
    intro i
    have H : D P k i=(D P k i-(θ k) i)+(θ k) i := by ring
    rw [H]
    simpa only [one_add_one_eq_two] using (abs_add_le _ _).trans (add_le_add (q i) (obs i))
  have PP : ∃ C : ℝ,0≤C ∧ ∀ᶠ k in l,sq3 ((n k)⁻¹ • Dn P k)≤C := by
    refine ⟨72*2^2,by norm_num,?_⟩
    simp_rw [nat]
    exact actual_spin_outer_native_covector_bounded_by_cartesian_rows H r n (D P) 2 (by norm_num) metric h N CB
  have small (f : SpaceModel→ℝ) (T : ∀ i,Tendsto (fun k=>D f k i) l (𝓝 0)) :
      Tendsto (fun k=>sq3 ((n k)⁻¹ • Dn f k)) l (𝓝 0) := by
    simp_rw [nat]
    exact actual_spin_outer_native_covector_small_from_same_cartesian_rows H r n (D f) metric h N (tendsto_pi_nhds.mpr T)
  have R := actual_outer_EPlus_error_tends_to_zero_from_actual_weak_fields S E X
    (Dn P) (Dn B) (Dn a) (Dn j) b aLim jLim (by
      filter_upwards [data,rows] with k d e
      exact ⟨d.2.2.1,e.1,e.2.1,e.2.2.1,e.2.2.2⟩)
    xsmall PP (small B bsmall) (small a asmall) (small j jsmall) aL jL bm
  have W₀ : ∃ C : ℝ,0≤C ∧ ∀ᶠ k in l,sq3 (W k)≤C :=
    ⟨18,by norm_num,actual_spin_outer_unit_ray_native_tangent_bounded H r (fun k=>(θ k).ofLp)
      (metric.mono fun _ h=>h.2.2) h θB⟩
  have P₀ := actual_spin_outer_radial_P_over_actual_lapse_tends_one (A.metric p) P x θ r n
    (metric.mono fun _ h=>h.2.2.1) (metric.mono fun _ h=>h.2.2.2) N pprice θB θS
  have T := (actual_outer_radial_EPlus_limit_from_native_tangent S E X (Dn P) W b R W₀ P₀).const_mul (2:ℝ)
  simp only [mul_one] at T
  apply T.congr'
  filter_upwards [data] with k d
  have read := actual_physicalTransportNativeEPlus_reads_same_book_slot ES Z p (x k)
    (S k) (b k) (E k) (X k) d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2
  rw [actual_spin_native_electric_reads_moving_vector,read]
  rfl

#print axioms actual_outer_true_marked_EPlus_weak_radial_limit
end
end EMClassification.Tod3.SpinEnd