import C30RSeatHorizontalSourceClock
import C30RSeatHorizontalLorentz
import C30RSeatHorizontalInducedVolume
import C30RTod5NativeStationaryWeightedRoomR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

set_option maxHeartbeats 0 in
/-- The true stationary writing on the unchanged physical exterior
already has an invertible tangent map. Prove this from the inverse
of the very same physical product and the true original orbit chart,
instead of asking for nondegeneracy from a graph still to be found. -/
theorem c30rTod5_actual_untouched_stationary_room_pays_its_own_all_four_tangent_columns_without_any_graph
    (D : RestActualOriginalPhysicalEndReceipt H τ) (p : C30RBase H)
    (z : SpaceTimeModel) (Z : c30rInsideSource H p z) :
    ∃ J : SpaceTimeModel≃L[ℝ]TVec (c30rSourceRoom D p z),
      J.toContinuousLinearMap=mfderiv STModel STModel (c30rSourceRoom D p) z := by
  classical
  let N := H.actualOutsideOpen
  let Q := C30RBase H
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  let e := extChartAt CutModel p
  let R := actualAxisRepack
  let f := c30rSourceRoom D p
  let z₀ : ℝ×Q := ((R z).1,e.symm (R z).2)
  let q₀ : N := D.product z₀
  have p₀ : f z=q₀.val := rfl
  let w : ℝ×Q→SpaceTimeModel := fun y=>R.symm (y.1,e y.2)
  let wt : N→SpaceTimeModel := w∘D.product.symm
  let read : M→SpaceTimeModel := fun x=>if U : x∈H.outside then wt ⟨x,U⟩ else z
  have reads (q : N) : read q.val=wt q := dif_pos q.property
  have base : (D.product.symm q₀).2=e.symm (R z).2 :=
    congrArg Prod.snd (D.product.symm_apply_apply z₀)
  have target : (R z).2∈e.target := Z
  have src : (D.product.symm q₀).2∈e.source := by rw [base]; exact e.symm.map_source target
  have hchart : ContMDiffAt CutModel CutModel ∞ e (D.product.symm q₀).2 :=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using src)
  have cpair : ContMDiffAt (RModel.prod CutModel) (RModel.prod CutModel) ∞
      (fun y : ℝ×Q=>(y.1,e y.2)) (D.product.symm q₀) :=
    contMDiff_fst.contMDiffAt.prodMk (hchart.comp _ contMDiff_snd.contMDiffAt)
  have rep : ContMDiff (RModel.prod CutModel) STModel ∞ R.symm := by
    have idP : ContMDiff (RModel.prod CutModel) (𝓘(ℝ,ℝ×SpaceModel)) ∞
        (id : (ℝ×SpaceModel)→ℝ×SpaceModel) :=
      (contMDiff_prod_module_iff (id : (ℝ×SpaceModel)→ℝ×SpaceModel)).mpr
        ⟨contMDiff_fst,contMDiff_snd⟩
    exact R.symm.contDiff.contMDiff.comp idP
  have sr : ContMDiffAt (RModel.prod CutModel) STModel ∞ w (D.product.symm q₀) :=
    rep.contMDiffAt.comp _ cpair
  have sub : ContMDiffAt STModel STModel ∞ (fun q : N=>read q.val) q₀ :=
    ((sr.comp q₀ D.productInverseSmooth.contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall reads))
  have amb : ContMDiffAt STModel STModel ∞ read (f z) := by
    rw [p₀]
    exact (contMDiffAt_subtype_iff (I:=STModel) (I':=STModel) (U:=N) (f:=read)).mp sub
  have near : read∘f=ᶠ[𝓝 z](id : SpaceTimeModel→SpaceTimeModel) := by
    have op : IsOpen {x : SpaceTimeModel | c30rInsideSource H p x} :=
      (isOpen_extChartAt_target p).preimage (continuous_snd.comp R.continuous)
    filter_upwards [op.mem_nhds Z] with x hx
    let q : N := D.product ((R x).1,e.symm (R x).2)
    change read q.val=x
    rw [reads]
    change R.symm (((D.product.symm q).1),e ((D.product.symm q).2))=x
    change (R x).2∈e.target at hx
    rw [show D.product.symm q=((R x).1,e.symm (R x).2) from D.product.symm_apply_apply _,
      e.right_inv hx,R.symm_apply_apply]
  let A : SpaceTimeModel→L[ℝ]TVec (f z) := mfderiv STModel STModel f z
  let B : TVec (f z)→L[ℝ]SpaceTimeModel := mfderiv STModel STModel read (f z)
  have comp (u : SpaceTimeModel) : B (A u)=u := by
    have g := near.mfderiv_eq (I:=STModel) (I':=STModel)
    rw [mfderiv_id] at g
    have value : mfderiv STModel STModel (read∘f) z u=u :=
      DFunLike.congr_fun g u
    exact (mfderiv_comp_apply z (amb.mdifferentiableAt (by simp))
      ((c30rSourceRoomSmooth D p z Z).mdifferentiableAt (by simp)) u).symm.trans value
  have inj : Injective A := (show LeftInverse B A from comp).injective
  let J := (LinearEquiv.ofBijective A.toLinearMap ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=A.toLinearMap) rfl).mp inj⟩).toContinuousLinearEquiv
  exact ⟨J,rfl⟩

private theorem c30rTod5_true_linear_chart_pair_reads_its_actual_matrix_product
    (F : SpaceTimeModel→L[ℝ]SpaceTimeModel) (u : SpaceTimeModel) (i : Ix4) :
    (∑ j : Ix4,F (eAxis j) i*u j)=F u i := by
  let P : SpaceTimeModel→L[ℝ]ℝ := (axisRead i).comp F
  calc
    _ = ∑ j : Ix4,P (u j • eAxis j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,smul_eq_mul]
      change F (eAxis j) i*u j=u j*F (eAxis j) i
      ring
    _ = _ := by rw [←map_sum,sum_smul_eAxis]; rfl

set_option maxHeartbeats 0 in
/-- The original untouched tensor field and its one actual tangent
map pay the Lorentz data in each old stationary chart. At s=1 the
original field pays directly. The denominator hypothesis is used
only at transformed parameters, so the old maximal section need
not be known in advance. -/
theorem c30rTod5_same_raw_original_chart_receives_its_true_sharp_Lorentz_data_before_any_local_graph
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (z : SpaceTimeModel)
    (Z : c30rInsideSource H p z)
    (regular : s=1 ∨ c30rOriginalF H (c30rSourceRoom D p z)<1) :
    let G := c30rGSharpFromOriginal D Q p s
    (G z).det<0 ∧ (G z).transpose=G z ∧ ∃ F : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ u v,actualFillingPair4 (G z) u v=graphMinkowskiPair (F u) (F v) := by
  intro G
  let x := c30rSourceRoom D p z
  obtain ⟨J,Jr⟩ := c30rTod5_actual_untouched_stationary_room_pays_its_own_all_four_tangent_columns_without_any_graph D p z Z
  have raw : ∃ A : TVec x≃L[ℝ]SpaceTimeModel,
      ∀ u v,c30rGlobalSharpTensor Q s x u v=graphMinkowskiPair (A u) (A v) := by
    rcases regular with sOne|f
    · subst s
      rw [c30rSharpIdentityAtOriginalParameter]
      exact H.lorentz x
    · exact c30rGlobalSharpNativeLorentzFrame Q s hs x f
  obtain ⟨A,hr⟩ := raw
  let F := J.trans A
  let K : R4 := fun a i=>F (eAxis i) a
  have read (u v : SpaceTimeModel) : chartB G z u v=graphMinkowskiPair (F u) (F v) := by
    rw [c30rTrueSharpChartAllTangentRead D Q p s z Z]
    change c30rGlobalSharpTensor Q s x ((mfderiv STModel STModel (c30rSourceRoom D p) z) u)
      ((mfderiv STModel STModel (c30rSourceRoom D p) z) v)=_
    rw [←Jr]
    exact hr (J u) (J v)
  have mat : G z=K.transpose*ηLorentzFour*K := by
    ext i j
    rw [show G z i j=c30rGlobalSharpTensor Q s x
      (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis i))
      (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis j)) from
      c30rEveryChartReadsSameSharpGlobalTensor D Q p s z Z i j,
      ←Jr,hr,actual_lorentz_normal_matrix,Matrix.mul_apply]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [Matrix.mul_diagonal,lorentzSign,K]
    rfl
  let L : R4 := fun a i=>F.symm (eAxis i) a
  have inv : L*K=1 := by
    ext i j
    have h := c30rTod5_true_linear_chart_pair_reads_its_actual_matrix_product
      F.symm.toContinuousLinearMap (F (eAxis j)) i
    change (∑ k : Ix4,L i k*K k j)=F.symm (F (eAxis j)) i at h
    rw [F.symm_apply_apply] at h
    simpa only [Matrix.mul_apply,Matrix.one_apply,eAxis] using h
  have kn : K.det≠0 := by
    intro eq
    have e := congrArg Matrix.det inv
    rw [Matrix.det_mul,eq,mul_zero,Matrix.det_one] at e
    exact zero_ne_one e
  have d : (G z).det= -(K.det^2) := by
    rw [mat,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,ηLorentzFour_det]
    ring
  have Sym : ∀ i j,G z i j=G z j i := by
    intro i j
    change c30rGSharpFromOriginal D Q p s z i j=c30rGSharpFromOriginal D Q p s z j i
    have m := c30rEveryChartReadsSameSharpGlobalTensor D Q p s z Z
    rw [m i j,m j i,←Jr,hr,hr]
    unfold graphMinkowskiPair
    simp only [mul_comm]
  refine ⟨d.trans_lt (neg_neg_of_pos (sq_pos_of_ne_zero kn)),?_,F,?_⟩
  · ext i j
    rw [Matrix.transpose_apply,Sym]
  · intro u v
    have swap : chartB G z u v=chartB G z v u := by
      rw [read,read]
      unfold graphMinkowskiPair
      simp only [mul_comm]
    rw [←read u v,swap,chartB_eval]
    unfold actualFillingPair4
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_same_raw_original_chart_receives_its_true_sharp_Lorentz_data_before_any_local_graph
