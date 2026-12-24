import C30RSeatSpin.OriginalPhysicalTheTrueBoundaryImmersionPullsBackTheSameOldMetricAndItselfPaysTheNativeAngularSpinComparisonsR4

/-! The fixed positive-depth plane of a real smooth product collar has
the actual angle projection as its smooth left inverse in each same
physical receiving chart. This supplies the immersion rank used in
the boundary Spin construction; it is not a separate geometric input. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ang" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)
local notation "ProdAngle" => ModelWithCorners.prod (𝓘(ℝ,ℝ)) Jℝ

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def actualSmoothEndFixedCutAngle (e : OpenPartialHomeomorph X (ℝ×Y)) (r : ℝ)
    (inside : ∀y,(r,y)∈e.target) : C(Y,X) :=
  ⟨fun y=>e.symm (r,y),
    e.symm.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) inside⟩

theorem the_actual_true_fixed_level_of_a_product_collar_is_injectively_parameterized_by_its_own_angle
    (e : OpenPartialHomeomorph X (ℝ×Y)) (r : ℝ) (inside : ∀y,(r,y)∈e.target) :
    Injective (actualSmoothEndFixedCutAngle e r inside) := by
  intro y z a
  change e.symm (r,y)=e.symm (r,z) at a
  have h := congrArg e a
  rw [e.right_inv (inside y),e.right_inv (inside z)] at h
  exact congrArg Prod.snd h

variable [ChartedSpace SpaceModel X] [IsManifold CutModel ∞ X]
  [ChartedSpace Ang Y] [IsManifold Jℝ ∞ Y]

theorem the_same_actual_end_product_with_its_real_smooth_inverse_pays_the_old_physical_writer_and_full_two_column_rank_on_its_fixed_level
    (A : ActualSpatialMetricAtlas X)
    (fw : ∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p) (A.chart p).source)
    (bw : ∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (e : OpenPartialHomeomorph X (ℝ×Y)) (r : ℝ) (inside : ∀y,(r,y)∈e.target)
    (ef : ContMDiffOn CutModel ProdAngle ∞ e e.source)
    (eb : ContMDiffOn ProdAngle CutModel ∞ e.symm e.target) :
    let f := actualSmoothEndFixedCutAngle e r inside
    (∀ i p,ContDiffOn ℝ ∞ (actualOldBoundaryAngularWriter A f i p)
        (actualOldBoundaryAngularWindow A f i p)) ∧
    ∀x : Y,Injective (ActualPhysicalBoundaryImmersion.deriv A f x (f x) (chartAt Ang x x)) := by
  intro f
  have smooth (i : Y) (p : X) : ContDiffOn ℝ ∞ (actualOldBoundaryAngularWriter A f i p)
      (actualOldBoundaryAngularWindow A f i p) := by
    intro z hz
    let a := chartAt Ang i
    let c := A.chart p
    let w (u : Ang) := (r,a.symm u)
    have sa : ContMDiffAt Jℝ Jℝ ∞ a.symm z :=
      (contMDiffOn_chart_symm (I:=Jℝ) (x:=i)).contMDiffAt (a.open_target.mem_nhds hz.1)
    have sw : ContMDiffAt Jℝ ProdAngle ∞ w z := contMDiffAt_const.prodMk sa
    have h₁ : ContMDiffAt ProdAngle CutModel ∞ e.symm (w z) :=
      eb.contMDiffAt (e.open_target.mem_nhds (inside (a.symm z)))
    have hc : ContMDiffAt CutModel CutModel ∞ c (e.symm (w z)) :=
      (fw p).contMDiffAt (c.open_source.mem_nhds hz.2)
    have hT : ContMDiffAt Jℝ CutModel ∞ (e.symm ∘ w) z := h₁.comp z sw
    have hC : ContMDiffAt Jℝ CutModel ∞ (actualOldBoundaryAngularWriter A f i p) z :=
      hc.comp z hT
    exact (contMDiffAt_iff_contDiffAt.mp hC).contDiffWithinAt
  refine ⟨smooth,?_⟩
  intro x
  let i := chartAt Ang x
  let p := f x
  let c := A.chart p
  let z := i x
  let F := actualOldBoundaryAngularWriter A f x p
  let R (s : SpaceModel) := i (e (c.symm s)).2
  let O := actualOldBoundaryAngularWindow A f x p
  have hi : x∈i.source := mem_chart_source Ang x
  have hp : f x∈c.source := A.memSource p
  have hO : IsOpen O := ActualPhysicalBoundaryImmersion.window_open (A:=A) (f:=f) x p
  have hz : z∈O := ActualPhysicalBoundaryImmersion.window_contains x p hi hp
  have val : F z=c (f x) := ActualPhysicalBoundaryImmersion.writer_point x p hi
  have eh : f x∈e.source := e.map_target (inside x)
  have er : e (f x)=(r,x) := e.right_inv (inside x)
  have sr : ContMDiffAt CutModel CutModel ∞ c.symm (F z) :=
    (bw p).contMDiffAt (c.open_target.mem_nhds (val.symm ▸ c.map_source hp))
  have sc : c.symm (F z)=f x := by rw [val,c.left_inv hp]
  have st : ContMDiffAt CutModel ProdAngle ∞ e (c.symm (F z)) :=
    ef.contMDiffAt (e.open_source.mem_nhds (sc.symm ▸ eh))
  have sa : ContMDiffAt Jℝ Jℝ ∞ i ((e (c.symm (F z))).2) := by
    rw [sc,er]
    exact (contMDiffOn_chart (I:=Jℝ) (x:=x)).contMDiffAt (i.open_source.mem_nhds hi)
  have s₁ : ContMDiffAt CutModel Jℝ ∞ R (F z) :=
    sa.comp (F z) (contMDiffAt_snd.comp (F z) (st.comp (F z) sr))
  have hF : DifferentiableAt ℝ F z := ((smooth x p).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hR : DifferentiableAt ℝ R (F z) :=
    (contMDiffAt_iff_contDiffAt.mp s₁).differentiableAt (by simp)
  have germ : (R ∘ F)=ᶠ[𝓝 z](id : Ang→Ang) := by
    filter_upwards [hO.eventually_mem hz] with u hu
    change i (e (c.symm (c (e.symm (r,i.symm u))))).2=u
    have hu' : e.symm (r,i.symm u)∈c.source := hu.2
    rw [c.left_inv hu',e.right_inv (inside (i.symm u))]
    exact i.right_inv hu.1
  have left := (((hR.hasFDerivAt.comp z hF.hasFDerivAt).congr_of_eventuallyEq germ.symm).fderiv).symm.trans
    (hasFDerivAt_id z).fderiv
  change Injective (fderiv ℝ F z)
  intro v w eq
  have a := congrArg (fun y : SpaceModel=>fderiv ℝ R (F z) y) eq
  change ((fderiv ℝ R (F z)).comp (fderiv ℝ F z)) v=
    ((fderiv ℝ R (F z)).comp (fderiv ℝ F z)) w at a
  rw [left] at a
  exact a

#print axioms the_same_actual_end_product_with_its_real_smooth_inverse_pays_the_old_physical_writer_and_full_two_column_rank_on_its_fixed_level
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
