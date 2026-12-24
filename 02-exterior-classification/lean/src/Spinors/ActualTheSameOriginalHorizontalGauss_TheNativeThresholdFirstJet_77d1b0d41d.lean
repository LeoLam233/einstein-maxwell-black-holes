import integration_tod3.SpinActualOneSidedTrueCompactSequence
import integration_tod3.PairedFluxActualKillingLapseDerivative

/-! The derivative data in the physical pointwise scalar price are
measured from the same p, N and trace-free K_H as the original Gauss book.
The threshold derivative is computed, not included as another field.
The later canonical slice second form is not identified with K_H here. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5300000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualUnreflectedPhysicalPairedGeometry.actual_true_threshold_bound_from_its_existing_original_lapse_price
    {t R : M→ℝ} {E Z : RestActualSpatialDivergenceField A}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) :
    ∀ x,0≤t x ∧ t x≤4/5 := by
  intro x
  rw [G.threshold]
  exact actual_physical_slot_threshold_below_one (G.S x)

structure ActualHorizontalPairedFirstGeometry
    {t R : M→ℝ} {E Z : RestActualSpatialDivergenceField A}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) where
  K : M→M3
  Ksym : ∀ x i j,K x i j=K x j i
  Ktrace : ∀ x,∑ i : Ix3,K x i i=0
  Ksq : ∀ x,matrixSq (K x)=(G.S x).K₂
  pSmooth : restActualSpatialWrittenSmooth A (fun x=>(G.S x).p)
  nSmooth : restActualSpatialWrittenSmooth A (fun x=>(G.S x).n)
  potential : ∀ x,actualNativeFrameD (A.metric x) ((fun z=>(G.S z).p) ∘ (A.chart x).symm) (A.chart x x)=
    (G.S x).n • G.fE x-cross3 (G.X x) (G.S x).magnetic
  lapse : ∀ x,actualNativeFrameD (A.metric x) ((fun z=>(G.S z).n) ∘ (A.chart x).symm) (A.chart x x)=
    (G.S x).p • G.fE x-matrixAt (K x) (G.X x)-G.b x • (G.S x).magnetic-
      pRaw (G.S x).a (G.S x).j (G.S x).E₁ (G.S x).B₁-((G.S x).n/2) • cross3 (G.X x) (G.S x).c

theorem ActualHorizontalPairedFirstGeometry.actual_the_same_original_lapse_and_potential_make_the_threshold_smooth
    {t R : M→ℝ} {E Z : RestActualSpatialDivergenceField A}
    {G : ActualUnreflectedPhysicalPairedGeometry t R E Z}
    (F : ActualHorizontalPairedFirstGeometry G) : restActualSpatialWrittenSmooth A t := by
  intro p
  let e := A.chart p
  let n := fun y=>(G.S (e.symm y)).n
  let a := fun y=>(G.S (e.symm y)).p
  have D (y : SpaceModel) (_ : y∈e.target) : a y+2≠0 :=
    (zero_lt_one.trans (G.S (e.symm y)).denominator).ne'
  have C : ContDiffOn ℝ ∞ (fun y=>(4/5:ℝ)*(n y/(a y+2))) e.target :=
    contDiffOn_const.mul ((F.nSmooth p).div ((F.pSmooth p).add contDiffOn_const) D)
  refine C.congr (fun y _=>?_)
  change t (e.symm y)=(4/5:ℝ)*(n y/(a y+2))
  rw [G.threshold]
  simp only [ActualPairSlot.t,ActualPairSlot.σ,ActualPairSlot.δ,div_eq_mul_inv,n,a]

theorem ActualHorizontalPairedFirstGeometry.actual_original_threshold_native_derivative_is_generated_by_the_same_two_Killing_rows
    {t R : M→ℝ} {E Z : RestActualSpatialDivergenceField A}
    {G : ActualUnreflectedPhysicalPairedGeometry t R E Z}
    (F : ActualHorizontalPairedFirstGeometry G) (x : M) :
    let p := fun z=>(G.S ((A.chart x).symm z)).p
    let n := fun z=>(G.S ((A.chart x).symm z)).n
    let y := A.chart x x
    let h := A.metric x
    let dp := actualNativeFrameD h p y
    let dn := actualNativeFrameD h n y
    let dt := actualNativeFrameD h (t ∘ (A.chart x).symm) y
    (F.K x 0 0+F.K x 1 1+F.K x 2 2=0) ∧
    dp=(G.S x).n • G.fE x-cross3 (G.X x) (G.S x).magnetic ∧
    dn=(G.S x).p • G.fE x-matrixAt (F.K x) (G.X x)-G.b x • (G.S x).magnetic-
      pRaw (G.S x).a (G.S x).j (G.S x).E₁ (G.S x).B₁-((G.S x).n/2) • cross3 (G.X x) (G.S x).c ∧
    dt=((4/5) * (G.S x).δ) • (dn-(G.S x).σ • dp) := by
  intro p n y h dp dn dt
  have trace : F.K x 0 0+F.K x 1 1+F.K x 2 2=0 := by
    simpa only [Fin.sum_univ_three,add_assoc] using F.Ktrace x
  refine ⟨trace,F.potential x,F.lapse x,?_⟩
  let e := A.chart x
  have xs : x∈e.source := A.memSource x
  have yt : y∈e.target := e.map_source xs
  have py : p y=(G.S x).p := congrArg (fun a=>(G.S a).p) (e.left_inv xs)
  have ny : n y=(G.S x).n := congrArg (fun a=>(G.S a).n) (e.left_inv xs)
  have pd : DifferentiableAt ℝ p y :=
    ((F.pSmooth x y yt).contDiffAt (e.open_target.mem_nhds yt)).differentiableAt (by simp)
  have nd : DifferentiableAt ℝ n y :=
    ((F.nSmooth x y yt).contDiffAt (e.open_target.mem_nhds yt)).differentiableAt (by simp)
  have nz : p y+2≠0 := by
    rw [py]
    exact (zero_lt_one.trans (G.S x).denominator).ne'
  have read : t ∘ e.symm=ᶠ[𝓝 y](fun z=>(4/5)*(n z/(p z+2))) := by
    apply Filter.Eventually.of_forall
    intro z
    change t (e.symm z)=_
    simp only [G.threshold,ActualPairSlot.t,ActualPairSlot.σ,ActualPairSlot.δ,div_eq_mul_inv,e,p,n]
  have eq := actual_true_threshold_differential_from_lapse_and_potential h p n (t ∘ e.symm) y pd nd nz read
  change dt=((4/5)*(p y+2)⁻¹) • (dn-(n y*(p y+2)⁻¹) • dp) at eq
  rw [py,ny] at eq
  exact eq

#print axioms ActualUnreflectedPhysicalPairedGeometry.actual_true_threshold_bound_from_its_existing_original_lapse_price
#print axioms ActualHorizontalPairedFirstGeometry.actual_the_same_original_lapse_and_potential_make_the_threshold_smooth
#print axioms ActualHorizontalPairedFirstGeometry.actual_original_threshold_native_derivative_is_generated_by_the_same_two_Killing_rows
end
end EMClassification.Tod3.SpinEnd
