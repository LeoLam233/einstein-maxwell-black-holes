import TOD4_ACTUAL_ORIENTATION_SHEETS_R5

/-! Original DOC orientation, recovered from its actual smooth chart
cocycle. The sheet at a chosen base point is specified independently
of F; the same value propagates across the whole actual exterior. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped ContDiff Manifold Topology BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualOrientationTransition_continuousOn (p q : M) :
    ContinuousOn (orientationTransitionDet p q)
      ((extChartAt STModel p).source ∩ (extChartAt STModel q).source) := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let U := e.source ∩ f.source
  let V := e.target ∩ e.symm ⁻¹' f.source
  have hV : IsOpen V :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage
      (isOpen_extChartAt_target p) (isOpen_extChartAt_source q)
  have hE : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) STModel 1 e.symm e.target :=
    contMDiffOn_extChartAt_symm p
  have hF : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) 1 f f.source := by
    simpa only [f,extChartAt_source] using
      (contMDiffOn_extChartAt (I:=STModel) (x:=q) (n:=1))
  have hG : ContDiffOn ℝ 1 (f ∘ e.symm) V := contMDiffOn_iff_contDiffOn.mp
    (hF.comp (hE.mono (fun _ y => y.1)) (fun _ y => y.2))
  have hJ : ContinuousOn (fderiv ℝ (f ∘ e.symm)) V := by
    refine (hG.continuousOn_fderivWithin hV.uniqueDiffOn le_rfl).congr ?_
    intro z hz
    exact (fderivWithin_of_isOpen hV hz).symm
  let B := fun z => writtenCoordMatrix (fderiv ℝ (f ∘ e.symm) z)
  have hEntry (i j : Ix4) : ContinuousOn (fun z => B z i j) V :=
    (axisRead i).continuous.comp_continuousOn (hJ.clm_apply continuousOn_const)
  have hd : ContinuousOn (fun z => (B z).det) V := by
    classical
    simp only [Matrix.det_apply']
    refine continuousOn_finsetSum _ (fun σ _ => continuousOn_const.mul ?_)
    have hprod (S : Finset Ix4) : ContinuousOn (fun z => ∏ i ∈ S, B z (σ i) i) V := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using (continuousOn_const (c:=(1:ℝ)))
      | @insert i S hi ih =>
        simp only [Finset.prod_insert hi]
        exact (hEntry (σ i) i).mul ih
    exact hprod Finset.univ
  have hmap : MapsTo e U V := by
    intro y hy
    refine ⟨e.map_source hy.1,?_⟩
    change e.symm (e y) ∈ f.source
    rw [e.left_inv hy.1]
    exact hy.2
  exact hd.comp ((continuousOn_extChartAt p).mono (fun _ hy => hy.1)) hmap

theorem actualExteriorOrientation
    (H : ClassificationInput (M:=M) (S:=S)) (b : H.outside) (c : Bool) :
    ∃ o : ActualOrientationOn H.outside,
      o.sign b.val (extChartAt STModel b.val b.val) = signFromSheet c := by
  classical
  obtain ⟨s,hs,hunit,htrans,hbase⟩ :=
    actualExterior_chartSheetOrientation H b c actualOrientationTransition_continuousOn
  let sign (p : M) (z : SpaceTimeModel) : ℝ :=
    if hz : (extChartAt STModel p).symm z ∈ H.outside then
      s p ⟨(extChartAt STModel p).symm z,hz⟩ else 1
  refine ⟨{sign := sign, continuous := ?_, sign_unit := ?_, transitions := ?_}, ?_⟩
  · intro p
    let e := extChartAt STModel p
    let U := e.target ∩ e.symm ⁻¹' H.outside
    let V : Set H.outside := Subtype.val ⁻¹' e.source
    have hF : Continuous (fun y : U => e.symm y.val) :=
      continuousOn_iff_continuous_domRestrict.mp ((continuousOn_extChartAt_symm p).mono (fun _ hy => hy.1))
    let F : U → H.outside := fun y => ⟨e.symm y.val,y.property.2⟩
    have hFs : Continuous F := hF.subtype_mk _
    let G : U → V := fun y => ⟨F y,e.map_target y.property.1⟩
    have hGs : Continuous G := hFs.subtype_mk _
    have hSr : Continuous (fun y : V => s p y.val) :=
      continuousOn_iff_continuous_domRestrict.mp (hs p)
    have hEq : (fun y : U => sign p y.val) = (fun y : U => s p (G y).val) := by
      funext y
      change (if hz : e.symm y.val ∈ H.outside then s p ⟨e.symm y.val,hz⟩ else 1) =
        s p (F y)
      exact dite_eq_left y.property.2
    change ContinuousOn (sign p) U
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun y : U => sign p y.val)
    rw [hEq]
    exact hSr.comp hGs
  · intro p z _ hz
    dsimp only [sign]
    rw [dite_eq_left hz]
    exact hunit p _
  · intro p q x hx hp hq
    dsimp only [sign]
    simp only [(extChartAt STModel p).left_inv hp,(extChartAt STModel q).left_inv hq,dite_eq_left hx]
    exact htrans p q x hx hp hq
  · have hbs : b.val ∈ (extChartAt STModel b.val).source := mem_extChartAt_source b.val
    change sign b.val (extChartAt STModel b.val b.val) = _
    dsimp only [sign]
    simp only [(extChartAt STModel b.val).left_inv hbs,dite_eq_left b.property]
    exact hbase

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOrientationTransition_continuousOn
#print axioms EMClassification.Tod4.actualExteriorOrientation
