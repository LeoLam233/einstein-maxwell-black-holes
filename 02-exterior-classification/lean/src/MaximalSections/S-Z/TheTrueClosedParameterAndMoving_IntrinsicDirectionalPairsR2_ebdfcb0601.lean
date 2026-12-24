import C30RTod5EveryActualSharpTensorUsesTheSameNativePathPairOnOverlappingGenuineReceivingCharts

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap TopologicalSpace
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_jointBand_parameter_derivative_continuous
    {E F C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace C] [ChartedSpace E C] [IsManifold (𝓘(ℝ,E)) ∞ C]
    (f : (ℝ×C)×ℝ→F) (U : Set ((ℝ×C)×ℝ)) (o : IsOpen U)
    (hf : ContMDiffOn ((RModel.prod (𝓘(ℝ,E))).prod RModel) (𝓘(ℝ,F)) ∞ f U) :
    ContinuousOn (fun y : ℝ×C=>fderiv ℝ (fun t : ℝ=>f (y,t)) 0 1)
      {y | (y,(0:ℝ))∈U} := by
  intro y Y₀
  let e := extChartAt (𝓘(ℝ,E)) y.2
  let g := fun z : (ℝ×E)×ℝ=>f ((z.1.1,e.symm z.1.2),z.2)
  have Ys : y.2∈e.source := mem_extChartAt_source y.2
  let z : (ℝ×E)×ℝ := ((y.1,e y.2),0)
  have GS (x : ℝ×C) (Xs : x.2∈e.source) (Xo : (x,(0:ℝ))∈U) :
      ContDiffAt ℝ ∞ g ((x.1,e x.2),0) := by
    let w : (ℝ×E)×ℝ := ((x.1,e x.2),0)
    have Xt : e x.2∈e.target := e.map_source Xs
    have et : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ e.symm (e x.2) :=
      (contMDiffOn_extChartAt_symm y.2).contMDiffAt ((isOpen_extChartAt_target y.2).mem_nhds Xt)
    have hp : ContMDiffAt (𝓘(ℝ,(ℝ×E)×ℝ))
        ((RModel.prod (𝓘(ℝ,E))).prod RModel) ∞
        (fun z : (ℝ×E)×ℝ=>((z.1.1,e.symm z.1.2),z.2)) w := by
      have v : ContDiff ℝ ∞ (fun z : (ℝ×E)×ℝ=>z.1.2) := contDiff_snd.comp contDiff_fst
      have h : ContDiff ℝ ∞ (fun z : (ℝ×E)×ℝ=>z.1.1) := contDiff_fst.comp contDiff_fst
      have c : ContDiff ℝ ∞ (fun z : (ℝ×E)×ℝ=>z.2) := contDiff_snd
      exact (h.contMDiff.contMDiffAt.prodMk (et.comp w v.contMDiff.contMDiffAt)).prodMk c.contMDiff.contMDiffAt
    have read : ((w.1.1,e.symm w.1.2),w.2)=(x,0) :=
      Prod.ext (Prod.ext rfl (e.left_inv Xs)) rfl
    have h : ContMDiffAt ((RModel.prod (𝓘(ℝ,E))).prod RModel) (𝓘(ℝ,F)) ∞ f
        ((w.1.1,e.symm w.1.2),w.2) := by
      rw [read]
      exact hf.contMDiffAt (o.mem_nhds Xo)
    exact contMDiffAt_iff_contDiffAt.mp (h.comp w hp)
  have smooth : ContDiffAt ℝ ∞ g z := GS y Ys Y₀
  have ec : ContinuousAt e y.2 :=
    ((contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using Ys)) :
      ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ e y.2).continuousAt
  have dc : ContinuousAt (fderiv ℝ g) z := (smooth.fderiv_right (m:=0) (by simp)).continuousAt
  let D : ℝ→L[ℝ] (ℝ×E)×ℝ := (0 : ℝ→L[ℝ] (ℝ×E)).prod (ContinuousLinearMap.id ℝ ℝ)
  let x₀ := fun x : ℝ×C=>((x.1,e x.2),(0:ℝ))
  have qC : ContinuousAt x₀ y :=
    (continuous_fst.continuousAt.prodMk (ec.comp continuous_snd.continuousAt)).prodMk continuousAt_const
  have qD : ContinuousAt (fun p : (ℝ×E)×ℝ=>fderiv ℝ g p (D 1)) z := dc.clm_apply continuousAt_const
  have good : ContinuousAt (fun x : ℝ×C=>fderiv ℝ g (x₀ x) (D 1)) y :=
    ContinuousAt.comp_of_eq (g:=fun p : (ℝ×E)×ℝ=>fderiv ℝ g p (D 1)) (f:=x₀) qD qC rfl
  have o₀ : IsOpen {x : ℝ×C | (x,(0:ℝ))∈U} :=
    o.preimage (continuous_id.prodMk continuous_const)
  have eq : (fun x : ℝ×C=>fderiv ℝ (fun t : ℝ=>f (x,t)) 0 1)=ᶠ[𝓝 y]
      (fun x : ℝ×C=>fderiv ℝ g (x₀ x) (D 1)) := by
    filter_upwards [((isOpen_extChartAt_source y.2).preimage continuous_snd).mem_nhds Ys,o₀.mem_nhds Y₀] with x X qU
    have qD : DifferentiableAt ℝ g (x₀ x) := (GS x X qU).differentiableAt (by simp)
    let p := fun t : ℝ=>((x.1,e x.2),t)
    have pD : HasFDerivAt p D 0 := (hasFDerivAt_const (x.1,e x.2) (0:ℝ)).prodMk (hasFDerivAt_id (0:ℝ))
    have E₀ : (fun t : ℝ=>f (x,t))=g∘p := by
      funext t
      change f (x,t)=f ((x.1,e.symm (e x.2)),t)
      rw [e.left_inv X]
    rw [E₀,(qD.hasFDerivAt.comp 0 pD).fderiv]
    rfl
  exact (good.congr_of_eventuallyEq eq).continuousWithinAt



variable {Q A J C E : Type*} [TopologicalSpace Q]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : Q→ℝ}
variable [TopologicalSpace C] [ChartedSpace E C]
variable [IsManifold (𝓘(ℝ,E)) ∞ C]
local notation "Iang" => (𝓘(ℝ,E))
local notation "Iband" => (RModel.prod Iang)

set_option maxHeartbeats 0 in
/-- The three true phase and radial pairings can be tested on a compact
product of the closed parameter and the moving physical angular band.
Continuity is in a single honest receiving room locally; it does not
assume continuity of the chart-selection function. -/
theorem c30rTod5_the_actual_parameter_and_signed_angular_band_have_a_joint_continuous_intrinsic_path_square
    (B : ActualPhysicalDoubleChartCover d A SpaceModel)
    {S : Set ℝ} (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) B S) :
    let X := ActualFillingDouble d
    let _ : ChartedSpace SpaceModel X := B.sameChartedSpace d
    ∀ (P : StationaryFlow C) (PS : ContMDiff Iband Iang ∞ (fun z : ℝ×C=>P.eval z.1 z.2))
      (D : ℝ×C→X) (U : TopologicalSpace.Opens (ℝ×C))
      (all : Icc (0:ℝ) 1×ˢ(univ : Set C)⊆U) (DS : ContMDiffOn Iband CutModel ∞ D U)
      (m : ℝ→ℝ) (ms : ContDiff ℝ ∞ m) (b : ℝ),
    let Y (y : C) : E := mfderiv RModel Iang (fun t : ℝ=>P.eval t y) 0 (1:ℝ)
    let L (z : ℝ×C) : ℝ×SpaceModel :=
      (1,(-m z.1) • (mfderiv Iband CutModel D z (0,Y z.2))+
        b • (mfderiv Iband CutModel D z (1,0)))
    ContinuousOn (fun v : ℝ×(ℝ×C)=>c30rTod5ActualSharpSignedPathPair B W v.1 (D v.2) (L v.2) (L v.2))
      (S×ˢ(Icc (0:ℝ) 1×ˢ(univ : Set C))) := by
  classical
  intro X inst P PS D U all DS m ms b Y U₁
  letI : ChartedSpace SpaceModel X := inst
  letI : IsManifold CutModel ∞ X := B.sameDoubleIsManifold d
  let K (q : ℝ×C) : (ℝ×E)→L[ℝ]SpaceModel := mfderiv Iband CutModel D q
  let R (q : ℝ×C) := K q (1,0)
  let V (z : ℝ×C) : SpaceModel := (-m z.1) • (K z (0,Y z.2))
  let L (b : ℝ) (q : ℝ×C) : ℝ×SpaceModel := (1,V q+b • R q)
  let O := Icc (0:ℝ) 1×ˢ(univ : Set C)
  let Qr (v : ℝ×(ℝ×C)) := c30rTod5ActualSharpSignedPathPair B W v.1 (D v.2) (L b v.2) (L b v.2)
  change ContinuousOn Qr (S×ˢO)
  intro v V₀
  let q := v.2
  have qO : q∈O := V₀.2
  let i := B.index d (D q)
  let e := B.chart i
  have xe : D q∈e.source := Classical.choose_spec (B.cover (D q))
  have maxi : e∈IsManifold.maximalAtlas CutModel ∞ X :=
    IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨i,rfl⟩
  let U' : Set (ℝ×C) := (U:Set (ℝ×C))∩D ⁻¹' e.source
  have Uo : IsOpen U' := DS.continuousOn.isOpen_inter_preimage U.isOpen e.open_source
  have qU : q∈U' := ⟨all qO,xe⟩
  have es : ContMDiffOn Iband (𝓘(ℝ,SpaceModel)) ∞ (e∘D) U' := by
    intro p hp
    exact ((contMDiffAt_of_mem_maximalAtlas maxi hp.2).comp p
      (DS.contMDiffAt (U.isOpen.mem_nhds hp.1))).contMDiffWithinAt
  let w (z : (ℝ×C)×ℝ) : ℝ×C :=
    (z.1.1+b*z.2,P.eval (-m z.1.1*z.2) z.1.2)
  have w₀ (z : ℝ×C) : w (z,0)=z := by
    rcases z with ⟨r,y⟩
    simp [w,P.zero]
  have ws : ContMDiff ((Iband).prod RModel) Iband ∞ w := by
    have r : ContMDiff ((Iband).prod RModel) RModel ∞ (fun z : (ℝ×C)×ℝ=>z.1.1) :=
      contMDiff_fst.comp contMDiff_fst
    have t : ContMDiff ((Iband).prod RModel) RModel ∞ (fun z : (ℝ×C)×ℝ=>z.2) := contMDiff_snd
    have y : ContMDiff ((Iband).prod RModel) Iang ∞ (fun z : (ℝ×C)×ℝ=>z.1.2) :=
      contMDiff_snd.comp contMDiff_fst
    have p : ContMDiff RModel RModel ∞ m := contMDiff_iff_contDiff.mpr ms
    exact (r.add (contMDiff_const.mul t)).prodMk (PS.comp (((p.comp r).neg.mul t).prodMk y))
  let f := (e∘D)∘w
  have fs : ContMDiffOn ((Iband).prod RModel) (𝓘(ℝ,SpaceModel)) ∞ f (w ⁻¹' U') :=
    es.comp ws.contMDiffOn (fun _ t=>t)
  have c := c30rTod5_jointBand_parameter_derivative_continuous f (w ⁻¹' U') (Uo.preimage ws.continuous) fs
  change ContinuousOn (fun z : ℝ×C=>fderiv ℝ (fun t : ℝ=>f (z,t)) 0 1) _ at c
  have c' := c.mono (show U'⊆{z | (z,(0:ℝ))∈w ⁻¹' U'} from fun z H=>by
    change w (z,0)∈U'
    rwa [w₀ z])
  let r (z : ℝ×C) := fderiv ℝ (fun t : ℝ=>f (z,t)) 0 1
  have cd : ContinuousOn r U' := c'
  have ec := es.continuousOn
  have par (z : ℝ×C) (H : z∈U') :
      r z=(mfderiv CutModel (𝓘(ℝ,SpaceModel)) e (D z)) (L b z).2 := by
    let v := fun u : ℝ=>P.eval u z.2
    have vs : ContMDiff RModel Iang ∞ v := PS.comp (contMDiff_id.prodMk contMDiff_const)
    have vD := vs.contMDiffAt.mdifferentiableAt (x:=(0:ℝ)) (by simp)
    let F : ℝ→L[ℝ]ℝ := b • ContinuousLinearMap.id ℝ ℝ
    let G : ℝ→L[ℝ]ℝ := (-m z.1) • ContinuousLinearMap.id ℝ ℝ
    have Fd : HasFDerivAt (fun u : ℝ=>z.1+b*u) F 0 := by
      simpa [F,smul_eq_mul] using (((hasFDerivAt_id (0:ℝ)).const_smul b).const_add z.1)
    have Gd : HasFDerivAt (fun u : ℝ=>(-m z.1)*u) G 0 := by
      have eq : (fun u : ℝ=>(-m z.1)*u)=(G : ℝ→ℝ) := by
        funext u
        rfl
      rw [eq]
      exact G.hasFDerivAt
    have Gm : HasMFDerivAt RModel RModel (fun u : ℝ=>(-m z.1)*u) 0 G := Gd.hasMFDerivAt
    have vD' : HasMFDerivAt RModel Iang v ((-m z.1)*(0:ℝ)) (mfderiv RModel Iang v 0) := by
      rw [show (-m z.1)*(0:ℝ)=0 from mul_zero _]
      exact vD.hasMFDerivAt
    have wd : HasMFDerivAt RModel Iband (fun u : ℝ=>w (z,u)) 0
        (F.prod ((mfderiv RModel Iang v 0).comp G)) := Fd.hasMFDerivAt.prodMk (vD'.comp 0 Gm)
    have eo : MDifferentiableAt CutModel (𝓘(ℝ,SpaceModel)) e (D z) :=
      (contMDiffAt_of_mem_maximalAtlas maxi H.2).mdifferentiableAt (by simp)
    have dd : MDifferentiableAt Iband CutModel D z := (DS.contMDiffAt (U.isOpen.mem_nhds H.1)).mdifferentiableAt (by simp)
    have ew : HasMFDerivAt Iband CutModel D (w (z,0)) (K z) := by rw [w₀]; exact dd.hasMFDerivAt
    have ez : HasMFDerivAt CutModel (𝓘(ℝ,SpaceModel)) e (D (w (z,0)))
        (mfderiv CutModel (𝓘(ℝ,SpaceModel)) e (D z)) := by rw [w₀]; exact eo.hasMFDerivAt
    have out := ((ez.comp _ ew).comp 0 wd).mfderiv
    rw [mfderiv_eq_fderiv] at out
    have I₁ : (F.prod ((mfderiv RModel Iang v 0).comp G)) 1=(b,(-m z.1) • Y z.2) := by
      apply Prod.ext
      · change F (1:ℝ)=b
        simp [F]
      · change (mfderiv RModel Iang v 0) (G (1:ℝ))=(-m z.1) • Y z.2
        have k : G (1:ℝ)=(-m z.1) • (1:ℝ) := rfl
        rw [k]
        exact (mfderiv RModel Iang v 0).map_smul (-m z.1) (1:ℝ)
    have I₂ : K z (b,(-m z.1) • Y z.2)=(L b z).2 := by
      have Z₀ : (b,(-m z.1) • Y z.2)=(-m z.1) • ((0:ℝ),Y z.2)+b • ((1:ℝ),(0:E)) := by
        ext <;> simp [smul_eq_mul]
      rw [Z₀,map_add,map_smul,map_smul]
    change fderiv ℝ (fun t : ℝ=>f (z,t)) 0 (1:ℝ)=_
    have read' := DFunLike.congr_fun out (1:ℝ)
    change fderiv ℝ (fun t : ℝ=>f (z,t)) 0 1 =
      (mfderiv CutModel (𝓘(ℝ,SpaceModel)) e (D z)) (K z ((F.prod ((mfderiv RModel Iang v 0).comp G)) 1)) at read'
    rw [I₁,I₂] at read'
    exact read'
  let vec := fun z : ℝ×C=>actualAxisRepack.symm ((1:ℝ),r z)
  let T := fun z : ℝ×(ℝ×C)=>W.actualTensor z.1 i ((e∘D) z.2)
  have vc : ContinuousOn vec U' := actualAxisRepack.symm.continuous.comp_continuousOn (continuousOn_const.prodMk cd)
  have tf : ContinuousOn (fun z : ℝ×(ℝ×C)=>(z.1,(e∘D) z.2)) (S×ˢU') :=
    continuous_fst.continuousOn.prodMk (ec.comp continuous_snd.continuousOn (fun z hz=>hz.2))
  have tc (l k : Ix4) : ContinuousOn (fun z=>T z l k) (S×ˢU') :=
    (W.glued_joint_within i l k).continuousOn.comp tf
      (fun z H=>⟨H.1,e.map_source H.2.2⟩)
  have pC : ContinuousOn (fun z=>actualFillingPair4 (T z) (vec z.2) (vec z.2)) (S×ˢU') := by
    unfold actualFillingPair4
    have eC (k : Ix4) : ContinuousOn (fun z : ℝ×(ℝ×C)=>vec z.2 k) (S×ˢU') :=
      ((show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4=>ℝ) k).continuous).comp_continuousOn
        (vc.comp continuous_snd.continuousOn (fun z H=>H.2))
    exact continuousOn_finset_sum _ (fun l _=>(continuousOn_finset_sum _ (fun k _=>(tc l k).mul (eC k))).mul (eC l))
  have eq : EqOn Qr (fun z=>actualFillingPair4 (T z) (vec z.2) (vec z.2)) (S×ˢU') := by
    intro z hz
    have e₁ := c30rTod5_the_intrinsic_sharp_path_pair_reads_any_actual_material_chart
      B W z.1 hz.1 (D z.2) i hz.2.2 (L b z.2) (L b z.2)
    dsimp only at e₁
    simpa only [Qr,T,vec,Function.comp_apply,L,par z.2 hz.2] using e₁
  have near : S×ˢU' ∈ 𝓝[S×ˢO] v := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((Uo.preimage continuous_snd).mem_nhds qU)] with a ha hq
    exact ⟨ha.1,hq⟩
  exact ((pC.congr eq) v ⟨V₀.1,qU⟩).mono_left
    (le_inf inf_le_left (Filter.le_principal_iff.mpr near))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_parameter_and_signed_angular_band_have_a_joint_continuous_intrinsic_path_square
