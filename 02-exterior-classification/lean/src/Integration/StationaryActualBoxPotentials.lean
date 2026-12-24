import integration_tod3.StationaryActualAffinePhysicalReceipts
import TOD4_ORIGINAL_PRIMITIVE_CHART_READ_R2

/-! The actual original global primitive is read into the affine
time chart. Its derivative is contraction with the original T,
now precisely coordinate zero, for any true two-tensor B. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryPrimitive
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : H.outside}

def ActualAffinePhysicalBox.readScalar (W : ActualAffinePhysicalBox H p) (a : M→ℝ)
    (x : SpaceTimeModel) : ℝ := a (W.read x).val

theorem ActualAffinePhysicalBox.scalar_stationary (W : ActualAffinePhysicalBox H p) (a : M→ℝ)
    (stat : ∀ x∈H.outside,∀ t : ℝ,a (H.flow.eval t x)=a x) :
    translationInvariantOn (eAxis 0) (W.readScalar a) W.dom := by
  intro t x _ _
  unfold readScalar
  rw [W.shift]
  exact stat (W.read x).val (W.read x).property t

theorem actual_chart_realPointContraction (B : Cov2) (x T : SpaceTimeModel) (i : Ix4) :
    chartB B x T (eAxis i)=∑ a,T a*B x a i := by
  rw [chartB_eval]
  have b (u : Ix4) : eAxis i u=if u=i then 1 else 0 := rfl
  simp only [b,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem ActualAffinePhysicalBox.scalar_derivative_reads (W : ActualAffinePhysicalBox H p)
    (a : M→ℝ) (B : MetricField M)
    (dA : ∀ x∈H.outside,HasMFDerivAt STModel RModel a x (B x (H.T x)))
    (x : SpaceTimeModel) (hx : x∈W.dom) :
    DifferentiableAt ℝ (W.readScalar a) x ∧
      ∀ i,chartPartial (W.readScalar a) x i=
        actualCoordinatePull W.coordinates (coordTensor B p.val) x 0 i := by
  let f := W.coordinates
  let e := extChartAt STModel p.val
  let old : SpaceTimeModel→ℝ := a ∘ e.symm
  let T := Tod4.writtenGenerator H.flow p.val
  let E := coordTensor B p.val
  have loc : ∀ᶠ y in 𝓝 x,y∈W.dom := W.dom_open.mem_nhds hx
  have target : f x∈e.target := (W.chart_original_domain hx).1
  have phys : e.symm (f x)∈H.outside := (W.chart_original_domain hx).2
  have hd := dA _ phys
  have oldD : DifferentiableAt ℝ old (f x) :=
    (Tod4.actualOriginalPrimitive_chartDerivative H B a p.val (f x) target hd).differentiableAt
  have fD := ((W.coordinates_smooth x hx).contDiffAt loc).differentiableAt (by simp)
  have ev : W.readScalar a =ᶠ[𝓝 x] (fun y=>old (f y)) := loc.mono (fun y hy=>by
    change a (W.read y).val=a (e.symm (e (W.read y).val))
    rw [e.left_inv (W.physical y hy)])
  have comp : DifferentiableAt ℝ (fun y=>old (f y)) x := oldD.comp x fD
  refine ⟨comp.congr_of_eventuallyEq ev,?_⟩
  intro i
  have ch (l : Ix4) : chartPartial old (f x) l=chartB E (f x) (T (f x)) (eAxis l) :=
    (Tod4.actualOriginalPrimitive_chart_contraction H B a p.val (f x) target hd l).trans
      (actual_chart_realPointContraction E (f x) (T (f x)) l).symm
  have read : chartPartial (W.readScalar a) x i=chartPartial (fun y=>old (f y)) x i := by
    unfold chartPartial
    rw [ev.fderiv_eq]
  rw [read,actual_scalarChartPartial_comp f old x i fD oldD]
  rw [actual_coordinatePull_chartB f E x fD 0 i,W.generator_coordinate x hx]
  have eSum := sum_smul_eAxis (fderiv ℝ f x (eAxis i))
  conv_rhs => rw [←eSum]
  simp only [map_sum,map_smul,smul_eq_mul,ch,actual_axis_jacobian f x fD]
  rfl

#print axioms ActualAffinePhysicalBox.scalar_stationary
#print axioms ActualAffinePhysicalBox.scalar_derivative_reads
end
end EMClassification.Tod3.ChartCovariance

