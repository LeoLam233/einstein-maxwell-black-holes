import C30RTod5OriginalCausalCoreReadsBothLiteralProductCopiesR3
import C30RTod5TheActualOriginalStationaryRoomSuppliesItsOwnInverseFourColumnR6
import C30RTod5BadRoomFromActualGraphsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}

/-- The old physical stationary chart and the inverse read of its actual
time and original orbit label are inverses on all tangent directions.
In particular this equality is for the original metric evaluated on
the velocities of the actual compact carrier, not only equality of
the centers or of the zero-time cut. -/
theorem c30rTod5_the_true_original_stationary_chart_reads_the_whole_metric_on_its_actual_inverse_clock_and_orbit_columns
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (z : SpaceTimeModel) (Z : c30rInsideSource H p z)
    (t : M→ℝ) (T : ∀ h q,t (D.product (h,q)).val=h)
    (v : M→SpaceModel) :
    let _ : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    let e := extChartAt CutModel p
    let x := c30rSourceRoom D p z
    ∀ (O : Set (C30RBase H)),IsOpen O→e.symm (actualAxisRepack z).2∈O→
      (∀ a : H.actualOutsideOpen,H.actualOrbitProjection a∈O→v a.val=e (H.actualOrbitProjection a)) →
      MDifferentiableAt STModel RModel t x→MDifferentiableAt STModel CutModel v x→
      let read (u : TVec x) := actualAxisRepack.symm
        (actualStationaryRealTangent (mfderiv STModel RModel t x u),mfderiv STModel CutModel v x u)
      (∀ u : TVec x,mfderiv STModel STModel (c30rSourceRoom D p) z (read u)=u) ∧
      ∀ u w : TVec x,
        actualFillingPair4 (c30rGSharpFromOriginal D Q p 1 z) (read u) (read w)=H.g x u w := by
  intro qAtlas e x O Oo X V tD vD read
  letI : ChartedSpace SpaceModel (C30RBase H) := qAtlas
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  let f := c30rSourceRoom D p
  have fD : MDifferentiableAt STModel STModel f z :=
    (c30rSourceRoomSmooth D p z Z).mdifferentiableAt (by simp)
  obtain ⟨J,Jr⟩ := c30rTod5_actual_untouched_stationary_room_pays_its_own_all_four_tangent_columns_without_any_graph D p z Z
  let a : SpaceTimeModel→ℝ := fun w=>(actualAxisRepack w).1
  let b : SpaceTimeModel→SpaceModel := fun w=>(actualAxisRepack w).2
  let A : SpaceTimeModel→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let B : SpaceTimeModel→L[ℝ]SpaceModel := (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  have sameT : (t∘f)=ᶠ[𝓝 z] a := Eventually.of_forall (fun w=>T (a w) (e.symm (b w)))
  have near : ∀ᶠ w in 𝓝 z,b w∈e.target ∧ e.symm (b w)∈O := by
    have F : Continuous b := continuous_snd.comp actualAxisRepack.continuous
    have bz : b z∈e.target := Z
    have E : ContinuousAt e.symm (b z) :=
      (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) p).continuousOn.continuousAt
        ((isOpen_extChartAt_target p).mem_nhds bz)
    have H := E.comp F.continuousAt
    filter_upwards [((isOpen_extChartAt_target p).preimage F).eventually_mem bz,H.tendsto.eventually (Oo.eventually_mem X)] with w R S
    exact ⟨R,S⟩
  have sameV : (v∘f)=ᶠ[𝓝 z] b := by
    filter_upwards [near] with w Hw
    let u := D.product (a w,e.symm (b w))
    have mark : H.actualOrbitProjection u=e.symm (b w) := D.orbit _ _
    have E : v u.val=e (H.actualOrbitProjection u) := V u (mark.symm ▸ Hw.2)
    change v u.val=b w
    rw [E,mark,e.right_inv Hw.1]
  have Trow (u : SpaceTimeModel) : mfderiv STModel RModel t x (J u)=a u := by
    have H := mfderiv_comp_apply z tD fD u
    rw [sameT.mfderiv_eq,mfderiv_eq_fderiv] at H
    change fderiv ℝ (A : SpaceTimeModel→ℝ) z u=
      mfderiv STModel RModel t x (mfderiv STModel STModel f z u) at H
    rw [ContinuousLinearMap.fderiv,←Jr] at H
    exact H.symm
  have Vrow (u : SpaceTimeModel) : mfderiv STModel CutModel v x (J u)=b u := by
    have H := mfderiv_comp_apply z vD fD u
    rw [sameV.mfderiv_eq,mfderiv_eq_fderiv] at H
    change fderiv ℝ (B : SpaceTimeModel→SpaceModel) z u=
      mfderiv STModel CutModel v x (mfderiv STModel STModel f z u) at H
    rw [ContinuousLinearMap.fderiv,←Jr] at H
    exact H.symm
  have rt (u : SpaceTimeModel) : read (J u)=u := by
    change actualAxisRepack.symm
      (actualStationaryRealTangent (mfderiv STModel RModel t x (J u)),
        mfderiv STModel CutModel v x (J u))=u
    rw [Trow,Vrow]
    change actualAxisRepack.symm (actualAxisRepack u)=u
    exact actualAxisRepack.symm_apply_apply u
  have inv (u : TVec x) : mfderiv STModel STModel f z (read u)=u := by
    have e := rt (J.symm u)
    rw [J.apply_symm_apply] at e
    change mfderiv STModel STModel (c30rSourceRoom D p) z (read u)=u
    rw [←Jr,e]
    exact J.apply_symm_apply u
  refine ⟨inv,?_⟩
  have sym := (c30rTod5_same_raw_original_chart_receives_its_true_sharp_Lorentz_data_before_any_local_graph
    D Q p 1 (by norm_num) z Z (Or.inl rfl)).2.1
  intro u w
  rw [c30rLead14_filling_pair_reads_the_same_symmetric_written_matrix _ _ _ _
      (fun i j=>congrArg (fun K : Matrix Ix4 Ix4 ℝ=>K i j) sym.symm),
    c30rTrueSharpChartAllTangentRead D Q p 1 z Z,c30rSharpIdentityAtOriginalParameter]
  change H.g x (mfderiv STModel STModel f z (read u)) (mfderiv STModel STModel f z (read w))=H.g x u w
  rw [inv,inv]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_true_original_stationary_chart_reads_the_whole_metric_on_its_actual_inverse_clock_and_orbit_columns
