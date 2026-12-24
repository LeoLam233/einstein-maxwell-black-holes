import C30RTod5OneCofinalOriginalHeightCarriesAllNativeMaximalGermsR3
import C30RTod5TheActualOriginalStationaryRoomSuppliesItsOwnInverseFourColumnR6
import C30RSeatHorizontalGraphNormal
import TOD4_MAXIMAL_GRAPH_SYMBOL_R8

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M := M) (S := S)} {τ : ℝ}

set_option maxHeartbeats 0 in
/-- The old cofinal pressure already makes the actual global section
spacelike, in exactly the form used by the original ADM/Jacobi book.
The same local height gives its unit normal; the real source inverse and
the actual spatial chart inverse imply injectivity of the physical tangent
three columns. No second choice of a section or of a future field is made. -/
theorem c30rTod5_the_actual_original_old_cofinal_maximal_germs_make_their_same_uncut_graph_spacelike_in_the_real_native_ADM_section
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (u : C30RBase H → ℝ) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let σ := fun p : C30RBase H => (D.product (u p, p)).val
    ContMDiff CutModel RModel ∞ u →
    (∀ p : C30RBase H, c30rTod5CofinalNativeMaximalAt D Q 1 p (c30rNativeHeight H u p)) →
    ∀ p (v : TangentSpace CutModel p), v ≠ 0 →
      0 < H.g (σ p) (mfderiv CutModel STModel σ p v) (mfderiv CutModel STModel σ p v) := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro σ us press p v vn
  let e := extChartAt CutModel p
  let y := e p
  let h := c30rNativeHeight H u p
  let z := c30rHeightPoint h y
  let f := c30rLocalGraphInSpacetime D p h
  have pS : p ∈ e.source := mem_extChartAt_source p
  have yT : y ∈ e.target := e.map_source pS
  have ei : ContMDiffAt CutModel CutModel ∞ e.symm y :=
    (contMDiffOn_extChartAt_symm (I := CutModel) (n := ∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds yT)
  have ef : ContMDiffAt CutModel CutModel ∞ e p :=
    contMDiffAt_extChartAt' (by simpa only [e, extChartAt_source] using pS)
  have hS : ContMDiffAt CutModel RModel ∞ h y := us.contMDiffAt.comp y ei
  have hd : DifferentiableAt ℝ h y := (contMDiffAt_iff_contDiffAt.mp hS).differentiableAt (by simp)
  have zi : c30rInsideSource H p z := by
    change (actualAxisRepack (c30rHeightPoint h y)).2 ∈ e.target
    rw [c30rHeightPoint_spatial]
    exact yT
  let G : SpaceModel →L[ℝ] SpaceTimeModel := actualAxisRepack.symm.toContinuousLinearMap.comp
    ((fderiv ℝ h y).prod (ContinuousLinearMap.id ℝ SpaceModel))
  have hjet : HasFDerivAt (c30rHeightPoint h) G y :=
    actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp y (hd.hasFDerivAt.prodMk (hasFDerivAt_id y))
  have sd := (c30rSourceRoomSmooth D p z zi).mdifferentiableAt (by simp)
  have fd : MDifferentiableAt CutModel STModel f y :=
    sd.comp y hjet.differentiableAt.mdifferentiableAt
  have germ : f ∘ e =ᶠ[𝓝 p] σ := by
    filter_upwards [(isOpen_extChartAt_source (I := CutModel) p).eventually_mem pS] with q qs
    have rwq : e.symm (e q) = q := e.left_inv qs
    change (D.product ((actualAxisRepack (actualAxisRepack.symm (u (e.symm (e q)), e q))).1,
      e.symm (actualAxisRepack (actualAxisRepack.symm (u (e.symm (e q)), e q))).2)).val = (D.product (u q, q)).val
    simp only [ContinuousLinearEquiv.apply_symm_apply, rwq]
  let a := mfderiv CutModel CutModel e p v
  have de : mfderiv CutModel STModel σ p v = mfderiv CutModel STModel f y a := by
    have s := mfderiv_comp_apply (I := CutModel) (I' := CutModel) (I'' := STModel) p fd
      (ef.mdifferentiableAt (by simp)) v
    change mfderiv CutModel STModel (f ∘ (e : C30RBase H → SpaceModel)) p v =
      mfderiv CutModel STModel f y a at s
    have ds : (mfderiv CutModel STModel (f ∘ e) p : SpaceModel →L[ℝ] SpaceTimeModel) =
      mfderiv CutModel STModel σ p := germ.mfderiv_eq
    exact (congrArg (fun A : SpaceModel →L[ℝ] SpaceTimeModel => A v) ds).symm.trans s
  have chartGerm : e.symm ∘ e =ᶠ[𝓝 p] id :=
    ((isOpen_extChartAt_source (I := CutModel) p).eventually_mem pS).mono (fun x hx => e.left_inv hx)
  have an : a ≠ 0 := by
    intro a0
    have d := mfderiv_comp_apply (I := CutModel) (I' := CutModel) (I'' := CutModel) p
      (ei.mdifferentiableAt (by simp)) (ef.mdifferentiableAt (by simp)) v
    change mfderiv CutModel CutModel (e.symm ∘ (e : C30RBase H → SpaceModel)) p v =
      mfderiv CutModel CutModel e.symm y a at d
    have deid : (mfderiv CutModel CutModel (e.symm ∘ e) p : SpaceModel →L[ℝ] SpaceModel) =
      mfderiv CutModel CutModel id p := chartGerm.mfderiv_eq
    have vv : mfderiv CutModel CutModel id p v = v := by simp only [mfderiv_id, ContinuousLinearMap.id_apply]
    have d := vv.symm.trans ((congrArg (fun A : SpaceModel →L[ℝ] SpaceModel => A v) deid).symm.trans d)
    change v = mfderiv CutModel CutModel e.symm y a at d
    rw [a0, map_zero] at d
    exact vn d
  obtain ⟨L, Lread⟩ :=
    c30rTod5_actual_untouched_stationary_room_pays_its_own_all_four_tangent_columns_without_any_graph D p z zi
  have df : mfderiv CutModel STModel f y a = L (G a) := by
    have t := mfderiv_comp_apply (I := CutModel) (I' := STModel) (I'' := STModel) y sd
      hjet.differentiableAt.mdifferentiableAt a
    change mfderiv CutModel STModel f y a =
      mfderiv STModel STModel (c30rSourceRoom D p) z (mfderiv CutModel STModel (c30rHeightPoint h) y a) at t
    rw [hjet.hasMFDerivAt.mfderiv, ← Lread] at t
    exact t
  have ga : G a ≠ 0 := by
    have t : (actualAxisRepack (G a)).2 = a := by
      change (actualAxisRepack (actualAxisRepack.symm (fderiv ℝ h y a, a))).2 = a
      rw [ContinuousLinearEquiv.apply_symm_apply]
    intro hG
    rw [hG, map_zero] at t
    exact an t.symm
  have fl : mfderiv CutModel STModel f y a ≠ 0 := by
    rw [df]
    intro h0
    exact ga (L.injective (h0.trans (map_zero L).symm))
  have vp : 0 < stationaryGraphPressure (c30rGSharpFromOriginal D Q p 1) (c30rHeightSlope h) z :=
    (press p).2
  obtain ⟨un, ort, _⟩ := c30rTrueStationaryGraphUnitNormal D Q p 1 h y hd zi vp
  rw [c30rSharpIdentityAtOriginalParameter] at un ort
  let ν := (mfderiv STModel STModel (c30rSourceRoom D p) z)
    (stationaryGraphNormalCoord (c30rGSharpFromOriginal D Q p 1) (c30rHeightSlope h) z)
  have na : H.g (f y) ν ν < 0 := un.trans_lt (by norm_num)
  have no : H.g (f y) (mfderiv CutModel STModel f y a) ν = 0 :=
    (actualMetric_symmetry H.g H.lorentz (f y) _ _).trans (ort a)
  have pos := actualTimelikeOrthogonalPositive H.g H.lorentz (f y) ν
    (mfderiv CutModel STModel f y a) na no fl
  have point : f y = σ p := c30rSourceRoom_reads_graph_event D p u
  let rows : M → SpaceTimeModel → ℝ := fun m b => H.g m b b
  change 0 < rows (f y) (mfderiv CutModel STModel f y a) at pos
  change 0 < rows (σ p) (mfderiv CutModel STModel σ p v)
  have hp := congrArg (fun m : M => rows m (mfderiv CutModel STModel f y a)) point
  have hd := congrArg (rows (σ p)) de
  exact pos.trans_le ((hp.trans hd.symm).le)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_original_old_cofinal_maximal_germs_make_their_same_uncut_graph_spacelike_in_the_real_native_ADM_section
