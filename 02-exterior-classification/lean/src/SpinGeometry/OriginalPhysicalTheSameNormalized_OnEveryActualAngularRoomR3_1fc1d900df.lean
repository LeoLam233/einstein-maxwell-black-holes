
import integration_tod3.RestActualInnerSameChartFubini

/-! Only the radial parameter of the very same normalized physical logarithmic
end is rescaled. The two remaining slots are the original angular chart,
and Lebesgue measure uses these same three ordered axes. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function MeasureTheory Tod4 RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => (ℝ × ℝ)
local notation "Y" => (ℝ × (ℝ × ℝ))
local notation "PC" => 𝓘(ℝ,E)
local notation "PY" => 𝓘(ℝ,Y)

def originalCylinderAxisLinear : SpaceModel ≃ₗ[ℝ] Y where
  toFun x := (x 0,(x 1,x 2))
  invFun y := WithLp.toLp 2 ![y.1,y.2.1,y.2.2]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv y := by rcases y with ⟨a,b,c⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def originalCylinderAxisCL : SpaceModel ≃L[ℝ] Y :=
  originalCylinderAxisLinear.toContinuousLinearEquiv

theorem the_actual_cylinder_columns_are_the_same_as_the_original_measured_radial_and_angular_axes :
    (originalCylinderAxisCL : SpaceModel → Y) = restMassInnerAxialProductEquiv ∧
    MeasurePreserving originalCylinderAxisCL (volume : Measure SpaceModel)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  have R : (originalCylinderAxisCL : SpaceModel → Y)=restMassInnerAxialProductEquiv := by
    funext z
    rfl
  exact ⟨R,R.symm ▸ rest_mass_actual_inner_axial_product_volume⟩

variable {Q C : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]
  [TopologicalSpace C] [ChartedSpace E C]

theorem the_same_original_normalized_degenerate_log_product_has_a_genuine_scaled_three_dimensional_chart_in_each_of_its_own_angular_rooms
    (k : OpenPartialHomeomorph Q (ℝ×C)) (χ : OpenPartialHomeomorph C E) (b s : ℝ)
    (kt : k.target=Ioi b×ˢ(univ:Set C))
    (kf : ContMDiffOn CutModel (RModel.prod PC) ∞ k k.source)
    (ki : ContMDiffOn (RModel.prod PC) CutModel ∞ k.symm k.target)
    (cf : ContMDiffOn PC PC ∞ χ χ.source)
    (ci : ContMDiffOn PC PC ∞ χ.symm χ.target) :
    ∃ e : OpenPartialHomeomorph Q SpaceModel,
      e.source={q | q∈k.source ∧ (k q).2∈χ.source} ∧
      e.target=originalCylinderAxisCL ⁻¹' (Ioo 0 (Real.exp (s-b))×ˢχ.target) ∧
      ContMDiffOn CutModel CutModel ∞ e e.source ∧ ContMDiffOn CutModel CutModel ∞ e.symm e.target ∧
      (∀q∈e.source,originalCylinderAxisCL (e q)=(Real.exp (s-(k q).1),χ (k q).2)) ∧
      (∀y∈e.target,k (e.symm y)=(s-Real.log (y 0),χ.symm (originalCylinderAxisCL y).2) ∧
        (k (e.symm y)).1= -Real.log (Real.exp (-s)*y 0)) ∧
      (∀q∈e.source,(s≤(k q).1 ∧ (k q).1≤s+1) ↔ Real.exp (-1)≤e q 0 ∧ e q 0≤1) := by
  let L := originalCylinderAxisCL
  let S : Set Q := {q | q∈k.source ∧ (k q).2∈χ.source}
  let U : Set SpaceModel := L ⁻¹' (Ioo 0 (Real.exp (s-b))×ˢχ.target)
  let w₀ : Q→Y := fun q=>(Real.exp (s-(k q).1),χ (k q).2)
  let w : Q→SpaceModel := L.symm ∘ w₀
  let v : SpaceModel→ℝ×C := fun y=>(s-Real.log (L y).1,χ.symm (L y).2)
  let v₀ : SpaceModel→Q := k.symm ∘ v
  have Sopen : IsOpen S := k.continuousOn.snd.isOpen_inter_preimage k.open_source χ.open_source
  have Uopen : IsOpen U := (isOpen_Ioo.prod χ.open_target).preimage L.continuous
  have toK : MapsTo v U k.target := by
    intro y hy
    change L y ∈ Ioo 0 (Real.exp (s-b))×ˢχ.target at hy
    rw [kt]
    refine ⟨?_,mem_univ _⟩
    change b<s-Real.log (L y).1
    have H := Real.log_lt_log hy.1.1 hy.1.2
    rw [Real.log_exp] at H
    linarith
  have toU : MapsTo w S U := by
    intro q hq
    have hq' := k.map_source hq.1
    rw [kt] at hq'
    change L (L.symm (w₀ q)) ∈ Ioo 0 (Real.exp (s-b))×ˢχ.target
    rw [L.apply_symm_apply]
    refine ⟨⟨Real.exp_pos _,Real.exp_lt_exp.mpr ?_⟩,χ.map_source hq.2⟩
    have hb : b<(k q).1 := hq'.1
    linarith
  have toS : MapsTo v₀ U S := by
    intro y hy
    have kv : v y ∈ k.target := toK hy
    have X : k (v₀ y)=v y := k.right_inv kv
    change v₀ y ∈ k.source ∧ (k (v₀ y)).2∈χ.source
    refine ⟨k.map_target kv,?_⟩
    rw [X]
    exact χ.map_target hy.2
  have left : LeftInvOn v₀ w S := by
    intro q hq
    have V : v (w q)= k q := by
      change (s-Real.log (L (L.symm (w₀ q))).1,χ.symm (L (L.symm (w₀ q))).2)=k q
      rw [L.apply_symm_apply]
      apply Prod.ext
      · change s-Real.log (Real.exp (s-(k q).1))=(k q).1
        rw [Real.log_exp]; ring
      · exact χ.left_inv hq.2
    change k.symm (v (w q))=q
    rw [V]
    exact k.left_inv hq.1
  have right : RightInvOn v₀ w U := by
    intro y hy
    have X : k (v₀ y)=v y := k.right_inv (toK hy)
    change L.symm (Real.exp (s-(k (v₀ y)).1),χ (k (v₀ y)).2)=y
    rw [X]
    have C : (Real.exp (s-(v y).1),χ (v y).2)=L y := by
      apply Prod.ext
      · change Real.exp (s-(s-Real.log (L y).1))=(L y).1
        rw [show s-(s-Real.log (L y).1)=Real.log (L y).1 by ring,Real.exp_log hy.1.1]
      · exact χ.right_inv hy.2
    rw [C,L.symm_apply_apply]
  have rs : ContMDiff RModel RModel ∞ (fun t:ℝ=>Real.exp (s-t)) :=
    contMDiff_iff_contDiff.mpr (Real.contDiff_exp.comp (contDiff_const.sub contDiff_id))
  have wS : ContMDiffOn CutModel CutModel ∞ w S := by
    have pk₁ : ContMDiff (RModel.prod PC) RModel ∞ (Prod.fst:ℝ×C→ℝ) := contMDiff_fst
    have pk₂ : ContMDiff (RModel.prod PC) PC ∞ (Prod.snd:ℝ×C→C) := contMDiff_snd
    have rr : ContMDiffOn CutModel RModel ∞ (fun q=>Real.exp (s-(k q).1)) S :=
      rs.comp_contMDiffOn ((pk₁.comp_contMDiffOn kf).mono (fun _ hx=>hx.1))
    have cc : ContMDiffOn CutModel PC ∞ (fun q=>χ (k q).2) S :=
      cf.comp ((pk₂.comp_contMDiffOn kf).mono (fun _ hx=>hx.1)) (fun _ hx=>hx.2)
    have both : ContMDiffOn CutModel PY ∞ w₀ S :=
      (contMDiffOn_prod_module_iff w₀).mpr ⟨rr,cc⟩
    have back : ContMDiff PY CutModel ∞ (L.symm : Y→SpaceModel) :=
      contMDiff_iff_contDiff.mpr L.symm.contDiff
    exact back.comp_contMDiffOn both
  have vU : ContMDiffOn CutModel (RModel.prod PC) ∞ v U := by
    have fv : ContDiff ℝ ∞ (fun y:SpaceModel=>(L y).1) := contDiff_fst.comp L.contDiff
    have rv : ContMDiffOn CutModel RModel ∞ (fun y:SpaceModel=>s-Real.log (L y).1) U := by
      intro y hy
      have hz : 0<(L y).1 := hy.1.1
      have ll : ContDiffAt ℝ ∞ Real.log ((L y).1) := Real.contDiffAt_log.mpr hz.ne'
      have lg : ContDiffAt ℝ ∞ (fun z:SpaceModel=>Real.log (L z).1) y := by
        change ContDiffAt ℝ ∞ (Real.log ∘ (fun z:SpaceModel=>(L z).1)) y
        exact ContDiffAt.comp (g:=Real.log) (f:=fun z:SpaceModel=>(L z).1) y ll fv.contDiffAt
      exact (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.sub lg)).contMDiffWithinAt
    have cv : ContMDiff CutModel PC ∞ (fun y:SpaceModel=>(L y).2) :=
      contMDiff_iff_contDiff.mpr (contDiff_snd.comp L.contDiff)
    exact rv.prodMk (ci.comp cv.contMDiffOn (fun _ hy=>hy.2))
  have vS : ContMDiffOn CutModel CutModel ∞ v₀ U := ki.comp vU toK
  let e : OpenPartialHomeomorph Q SpaceModel :=
    {toFun:=w,invFun:=v₀,source:=S,target:=U,map_source':=toU,map_target':=toS,
     left_inv':=left,right_inv':=right,open_source:=Sopen,open_target:=Uopen,
     continuousOn_toFun:=wS.continuousOn,continuousOn_invFun:=vS.continuousOn}
  refine ⟨e,rfl,rfl,wS,vS,?_,?_,?_⟩
  · intro q _
    exact L.apply_symm_apply (w₀ q)
  · intro y hy
    have X : k (e.symm y)=v y := k.right_inv (toK hy)
    have p : 0<y 0 := hy.1.1
    refine ⟨X,?_⟩
    rw [X]
    change s-Real.log (y 0)= -Real.log (Real.exp (-s)*y 0)
    rw [Real.log_mul (Real.exp_ne_zero _) p.ne',Real.log_exp]
    ring
  · intro q _
    have E₀ : e q 0=Real.exp (s-(k q).1) :=
      congrArg Prod.fst (L.apply_symm_apply (w₀ q))
    rw [E₀,← Real.exp_zero,Real.exp_le_exp,Real.exp_le_exp]
    constructor <;> rintro ⟨a,c⟩ <;> constructor <;> linarith
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.the_actual_cylinder_columns_are_the_same_as_the_original_measured_radial_and_angular_axes
#print axioms EMClassification.Tod3.C30RSeatFlux.the_same_original_normalized_degenerate_log_product_has_a_genuine_scaled_three_dimensional_chart_in_each_of_its_own_angular_rooms
