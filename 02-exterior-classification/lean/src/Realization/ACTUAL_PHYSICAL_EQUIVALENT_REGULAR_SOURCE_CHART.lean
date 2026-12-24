import TOD2_REALIZATION_ACTUAL_WRITTEN_OPEN_MODEL_ONE_FIXED_ROOM_R3
import TOD2_REALIZATION_ACTUAL_ELECTROVAC_FROM_SAME_SMOOTH_INVERSE_GERM_R2

/-! A real open Euclidean source map gives the physical equations
in any receiving chart once the same physical tangent columns
carry the verified original coordinate tensors. Used for both
KN and MP native collars, not just a regular test slice. -/
namespace EMClassification.ConverseGlue
open Set Filter Function TopologicalSpace EMClassification.Tod3.ChartCovariance
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation "E" => SpaceTimeModel

theorem actual_physical_equations_in_any_chart_from_same_regular_parametrized_source
    {X:Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold STModel ∞ X]
    (D:Opens E) (f:D→X) (S:ContMDiff STModel STModel ∞ f)
    (J:∀x:D,Bijective (mfderiv STModel STModel f x))
    (g F:MetricField X) (g₀ F₀:Cov2)
    (m:∀ x:D,∀i j:Ix4,
      g (f x) (mfderiv STModel STModel f x (eAxis i)) (mfderiv STModel STModel f x (eAxis j))=g₀ x.val i j ∧
      F (f x) (mfderiv STModel STModel f x (eAxis i)) (mfderiv STModel STModel f x (eAxis j))=F₀ x.val i j)
    (GS:∀i j,ContDiffOn ℝ ∞ (fun y=>g₀ y i j) (D:Set E))
    (FS:∀i j,ContDiffOn ℝ ∞ (fun y=>F₀ y i j) (D:Set E))
    (SG:∀y,(g₀ y).transpose=g₀ y) (SF:∀y∈(D:Set E),(F₀ y).transpose= -F₀ y)
    (NG:∀y∈(D:Set E),(g₀ y).det<0) (EQ:∀y∈(D:Set E),EinsteinMaxwellAt g₀ F₀ y)
    (p:X) (y:E) (Y:y∈(extChartAt STModel p).target)
    (x:D) (hx:f x=(extChartAt STModel p).symm y) :
    EinsteinMaxwellAt (coordTensor g p) (coordTensor F p) y := by
  let e:=extChartAt STModel p
  have hx₀:f x=e.symm y:=hx
  have X₀ : f x∈e.source := by rw [hx₀];exact e.map_target Y
  have X₁ : e (f x)=y := (congrArg e hx₀).trans (e.right_inv Y)
  let a:=extChartAt STModel x
  let W:=e∘f∘a.symm
  obtain ⟨O,op,XO,OT,OD,SW,JW,pull⟩:=
    actual_open_model_fixed_written_room_has_true_chart_Jacobian_and_tensors D f x p S X₀ J
  obtain ⟨B,matchW,_,yT,invX,_⟩:=
    actual_open_model_map_with_true_tangent_inverse_has_smooth_written_inverse D f x p S X₀ (J x)
  have YB : y∈B.target:=X₁ ▸ yT
  have BY : B.symm y=x.val:=X₁ ▸ invX
  have A₀ : ∀ᶠ z in 𝓝 y,z∈B.target:=B.open_target.mem_nhds YB
  have C₀ : ContinuousAt (B.symm:E→E) y:=B.continuousOn_symm.continuousAt A₀
  have BO : B.symm y∈O:=BY.symm ▸ XO
  obtain ⟨δ,d0,dN⟩:=Metric.mem_nhds_iff.mp (A₀.and (C₀.eventually (op.mem_nhds BO)))
  let V:=Metric.ball y δ
  have GF (z:E) (Z:z∈O) :
      actualCoordinatePull W (coordTensor g p) z=g₀ z∧
      actualCoordinatePull W (coordTensor F p) z=F₀ z := by
    have h:(a.symm z).val=z:=
      (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns D x z (OT Z) 0).1
    constructor
    · ext i j
      exact (pull g z Z i j).trans ((m (a.symm z) i j).1.trans (congrArg (fun z:E=>g₀ z i j) h))
    · ext i j
      exact (pull F z Z i j).trans ((m (a.symm z) i j).2.trans (congrArg (fun z:E=>F₀ z i j) h))
  exact actual_receiving_electrovac_from_same_source_inverse_and_two_open_pulls W B matchW O V op
    Metric.isOpen_ball (fun z Z=>(dN Z).1) (fun z Z=>(dN Z).2) SW JW
    (coordTensor g p) (coordTensor F p) g₀ F₀
    (fun z Z=>(GF z Z).1) (fun z Z=>(GF z Z).2)
    (fun i j=>(GS i j).mono OD) (fun i j=>(FS i j).mono OD) SG
    (fun z Z=>SF z (OD Z)) (fun z Z=>NG z (OD Z)) (fun z Z=>EQ z (OD Z))
    y (Metric.mem_ball_self d0)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_physical_equations_in_any_chart_from_same_regular_parametrized_source
