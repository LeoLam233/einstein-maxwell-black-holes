import integration_tod3.RecoveryActualMatchingMPChartReadsTrueRawHarmonicDevelopedOrbit
import integration_tod3.RestActualOriginalNativeProductHarmonicMetric

/-! A full developed region can be exterior to a closed ball, not just a set of punctures. Generalize the true original product chart proof of RecoveryActualTrueGlobalMPChartFromOrbitAndStaticClock without changing H, its clock, or its product. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestHarmonic MPCenters ConverseGlue
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_one_true_stationary_product_and_one_orbit_chart_write_the_whole_open_original_exterior
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (O : Set SpaceTimeModel) (α : ℝ) (a0 : 0<α)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (src : e.source=univ)
    (tar : ∀ z:SpaceTimeModel,restActualGraphProjection z∈e.target ↔ z∈O)
    (κ : SpaceModel→ℝ) (κs : ContDiffOn ℝ ∞ κ e.target) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ∃ C : ChartDiffeo H.outside O,
      (∀ t q,C.toFun (D.product (t,q)).val=restTimeWrittenSlice (α⁻¹*t+κ (e q)) (e q)) ∧
      (∀ z∈O,C.invFun z=(D.product (α*(z 0-κ (restActualGraphProjection z)),e.symm (restActualGraphProjection z))).val) ∧
      ∀ x∈H.outside,∀ t:ℝ,C.toFun (H.flow.eval t x)=C.toFun x+(t/α) • eAxis 0 := by
  classical
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro ef ei
  let V := restActualGraphProjection ⁻¹' e.target
  let f₀ := restMassActualProductChartWrite D.product e α
  let g₀ := restMassActualProductChartRead D.product e α
  let l := restActualGraphTimeShear κ
  let r := restActualGraphTimeShear (fun y=> -κ y)
  let f := fun x:M=>if h:x∈H.outside then l (f₀ ⟨x,h⟩) else 0
  let g := fun z:SpaceTimeModel=>(g₀ (r z)).val
  have s₀ (q : OrbitSpace H.flow H.outside) : q∈e.source := by rw [src];exact mem_univ _
  have reg : V=O := Set.ext tar
  have proj (v : SpaceModel→ℝ) (z : SpaceTimeModel) : restActualGraphProjection (restActualGraphTimeShear v z)=restActualGraphProjection z := by
    unfold restActualGraphTimeShear
    rw [map_add,map_smul,rest_actual_graph_projection_axis0,smul_zero,add_zero]
  have L (z : SpaceTimeModel) : l (r z)=z := by
    change r z+κ (restActualGraphProjection (r z)) • eAxis 0=z
    rw [show restActualGraphProjection (r z)=restActualGraphProjection z from proj _ _]
    change z+(-κ (restActualGraphProjection z)) • eAxis 0+κ (restActualGraphProjection z) • eAxis 0=z
    rw [neg_smul]
    abel
  have R (z : SpaceTimeModel) : r (l z)=z := by
    change l z+(-κ (restActualGraphProjection (l z))) • eAxis 0=z
    rw [show restActualGraphProjection (l z)=restActualGraphProjection z from proj _ _]
    change z+κ (restActualGraphProjection z) • eAxis 0+(-κ (restActualGraphProjection z)) • eAxis 0=z
    rw [neg_smul]
    abel
  have rv (z : SpaceTimeModel) (hz : z∈V) : r z∈V := by
    change restActualGraphProjection (r z)∈e.target
    rwa [show restActualGraphProjection (r z)=restActualGraphProjection z from proj _ _]
  have base (x : H.actualOutsideOpen) : f₀ x∈V := by
    change restActualGraphProjection (restTimeWrittenSlice _ _)∈e.target
    rw [rest_actual_graph_projection_slice]
    exact e.map_source (s₀ _)
  have fr (x : H.actualOutsideOpen) : f x.val=l (f₀ x) := dite_eq_left x.property
  have ff : MapsTo f H.outside O := by
    intro x hx
    let x₀ : H.actualOutsideOpen := ⟨x,hx⟩
    change f x₀.val∈O
    rw [fr,←reg]
    change restActualGraphProjection (l (f₀ x₀))∈e.target
    rw [show restActualGraphProjection (l (f₀ x₀))=restActualGraphProjection (f₀ x₀) from proj _ _]
    exact base _
  have gg (z : SpaceTimeModel) : g z∈H.outside := (g₀ (r z)).property
  have fs : ContMDiff STModel NativeSpaceTimeModel ∞ f₀ := by
    have p := rest_mass_actual_product_chart_write_smooth D.product e α D.productInverseSmooth ef
    apply contMDiffOn_univ.mp
    exact p.mono (fun _ _=>s₀ _)
  have ls : ContMDiffOn NativeSpaceTimeModel NativeSpaceTimeModel ∞ l V :=
    contMDiffOn_iff_contDiffOn.mpr (rest_actual_graph_time_shear_smooth κ e.target κs)
  have rs : ContMDiffOn NativeSpaceTimeModel NativeSpaceTimeModel ∞ r V :=
    contMDiffOn_iff_contDiffOn.mpr (rest_actual_graph_time_shear_smooth _ _ κs.neg)
  have gs : ContMDiffOn NativeSpaceTimeModel STModel ∞ g V :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
      ((rest_mass_actual_product_chart_read_smooth D.product e α D.productSmooth ei).comp rs rv)
  have ts : ContMDiff STModel NativeSpaceTimeModel ∞ (l ∘ f₀) :=
    contMDiffOn_univ.mp (ls.comp fs.contMDiffOn (fun x _=>base x))
  let C : ChartDiffeo H.outside O := {
    toFun := f
    invFun := g
    mapsTo := ff
    mapsInv := fun z _=>gg z
    left_inv := by
      intro x hx
      let a : H.actualOutsideOpen := ⟨x,hx⟩
      change (g₀ (r (f a.val))).val=a.val
      rw [fr,R]
      exact congrArg Subtype.val (rest_mass_actual_product_chart_write_read_exact D.product e α a0.ne' a (s₀ _))
    right_inv := by
      intro z hz
      change f (g₀ (r z)).val=z
      rw [fr]
      have h := rest_mass_actual_product_chart_read_write_exact D.product e α a0.ne' (r z) (rv z (reg.symm ▸ hz))
      exact (congrArg l h).trans (L z)
    smooth := by
      intro x hx
      let a : H.actualOutsideOpen := ⟨x,hx⟩
      have eq : (fun x:H.actualOutsideOpen=>f x.val)=l ∘ f₀ := funext fr
      have u : ContMDiffAt STModel NativeSpaceTimeModel ∞ (fun x:H.actualOutsideOpen=>f x.val) a := eq.symm ▸ ts.contMDiffAt
      exact ((contMDiffAt_subtype_iff (I:=STModel) (I':=STModel) (U:=H.actualOutsideOpen) (f:=f)).mp u).contMDiffWithinAt
    inv_smooth := reg ▸ gs }
  have rd (t : ℝ) (q : OrbitSpace H.flow H.outside) : C.toFun (D.product (t,q)).val=restTimeWrittenSlice (α⁻¹*t+κ (e q)) (e q) := by
    change f (D.product (t,q)).val=_
    rw [fr]
    change l (restTimeWrittenSlice (α⁻¹*(D.product.symm (D.product (t,q))).1) (e (D.product.symm (D.product (t,q))).2))=_
    rw [D.product.symm_apply_apply]
    exact rest_actual_graph_time_shear_really_translates κ _ _
  refine ⟨C,rd,?_,?_⟩
  · intro z _
    change (D.product (α*(r z) 0,e.symm (restActualGraphProjection (r z)))).val=_
    rw [show restActualGraphProjection (r z)=restActualGraphProjection z from proj _ _]
    have cs : r z 0=z 0-κ (restActualGraphProjection z) := by
      change z 0+(-κ (restActualGraphProjection z))*1=_
      ring
    rw [cs]
  · intro x hx t
    let a : H.actualOutsideOpen := ⟨x,hx⟩
    let z := D.product.symm a
    have xv : x=(D.product (z.1,z.2)).val := (congrArg Subtype.val (D.product.apply_symm_apply a)).symm
    have st : H.flow.eval t x=(D.product (t+z.1,z.2)).val := by
      calc
        _=H.flow.eval t (H.flow.eval z.1 (D.product (0,z.2)).val) := by conv_lhs => rw [xv,D.flow]
        _=H.flow.eval (t+z.1) (D.product (0,z.2)).val := (H.flow.add t z.1 _).symm
        _=_ := (D.flow _ _).symm
    rw [st,rd,xv,rd,rest_mass_actual_written_time_translate_axis_exact]
    congr 1
    ring

#print axioms kn_actual_one_true_stationary_product_and_one_orbit_chart_write_the_whole_open_original_exterior
end
end EMClassification.Tod3.Recovery