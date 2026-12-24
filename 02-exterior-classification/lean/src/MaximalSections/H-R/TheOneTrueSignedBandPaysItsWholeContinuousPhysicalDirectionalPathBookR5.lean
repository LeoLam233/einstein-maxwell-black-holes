import C30RTod5ActualAngularCappedBandPaysItsWholePathBookR5
import C30RTod5TheSameOriginalADMPathPairCanBeReadInEveryRealChartOfItsPhysicalDoubleR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap TopologicalSpace
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem actualBand_parameter_derivative_continuous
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

section PhysicalArbitraryAngularModel
variable {B C E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [TopologicalSpace C] [ChartedSpace E C]

local notation "I" => 𝓘(ℝ,E)
local notation "Icurve" => 𝓘(ℝ,ℝ×ℝ)
local notation "J" => (RModel.prod I)

/-- The circle-flow tangent at every angular phase is the same
original angular generator at the reached label. In particular no
term proportional to the total global stationary time occurs in
the radial derivative of the collar. -/
private theorem actualBand_shifted_phase_derivative
    (P : StationaryFlow C)
    (PS : ContMDiff J I ∞ (fun z : ℝ×C=>P.eval z.1 z.2))
    (p : C) (t : ℝ) :
    mfderiv RModel I (fun a : ℝ=>P.eval a p) t (1:ℝ)=
      mfderiv RModel I (fun a : ℝ=>P.eval a (P.eval t p)) 0 (1:ℝ) := by
  let f := fun a : ℝ=>P.eval a (P.eval t p)
  let d := fun a : ℝ=>a-t
  have fs : ContMDiff RModel I ∞ f := PS.comp (contMDiff_id.prodMk contMDiff_const)
  have dD : HasFDerivAt d (ContinuousLinearMap.id ℝ ℝ) t :=
    (hasFDerivAt_id t).sub_const t
  have eq : (fun a : ℝ=>P.eval a p)=f∘d := by
    funext a
    change P.eval a p=P.eval (a-t) (P.eval t p)
    rw [←P.add,sub_add_cancel]
  rw [eq,mfderiv_comp _ (fs.contMDiffAt.mdifferentiableAt (by simp)) dD.hasMFDerivAt.mdifferentiableAt,
    dD.hasMFDerivAt.mfderiv]
  change mfderiv RModel I f (t-t) (1:ℝ)=_
  rw [sub_self]

/-- A true opened finite collar, with the original angular flow
and its own co-rotating characteristic direction, produces the
entire signed two-way path-book input. The only estimates needed
are scalar readings on the compact space of radius and material
label. The group law extends them to every angular clock phase. -/
private theorem actualBand_physical_prices_any_angular_model
    [Nonempty C] [CompactSpace C]
    (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (p : B)→ActualFillingWrittenVector p)
    (P : StationaryFlow C)
    (PS : ContMDiff J I ∞ (fun z : ℝ×C=>P.eval z.1 z.2))
    (D : ℝ×C→B) (U : Opens (ℝ×C))
    (all : ∀ (r : ℝ) (y : C),r∈Icc (0:ℝ) 1→(r,y)∈U)
    (DS : ContMDiffOn J CutModel ∞ D U)
    (m : ℝ→ℝ) (mC : Continuous m) :
    let Y (y : C) : E := mfderiv RModel I (fun t : ℝ=>P.eval t y) 0 (1:ℝ)
    let W := Icc (0:ℝ) 1×ˢ(univ : Set C)
    let K (q : ℝ×C) : (ℝ×E)→L[ℝ]SpaceModel := mfderiv J CutModel D q
    let G (q : ℝ×C) := K q (0,Y q.2)
    let R (q : ℝ×C) := K q (1,0)
    let V (q : ℝ×C) := (-m q.1) • G q
    let p₀ (q : ℝ×C) := filledADMShiftPair (A (D q)) (h (D q)) (Z (D q)) 1 (1,V q) (1,V q)
    let p₁ (q : ℝ×C) := h (D q) (V q+Z (D q)) (R q)+h (D q) (R q) (V q+Z (D q))
    let p₂ (q : ℝ×C) := h (D q) (R q) (R q)
    ContinuousOn p₀ W→ContinuousOn p₁ W→ContinuousOn p₂ W→
    (∀ q∈W,p₀ q<0)→
    ∃ F : C30RLead14FilledPhysicalBand A h Z C,
      F.point=(fun y z=>D (z.2,P.eval z.1 y)) ∧ F.speed=m := by
  intro Y W K G R V p₀ p₁ p₂ c₀ c₁ c₂ cone
  have Wc : IsCompact W := isCompact_Icc.prod isCompact_univ
  have WN : W.Nonempty := ⟨(0,Classical.choice inferInstance),⟨⟨le_rfl,zero_le_one⟩,mem_univ _⟩⟩
  obtain ⟨q₀,h₀,G₀⟩ := Wc.exists_isMaxOn WN c₀
  obtain ⟨q₁,_h₁,G₁⟩ := Wc.exists_isMaxOn WN c₁.abs
  obtain ⟨q₂,_h₂,G₂⟩ := Wc.exists_isMaxOn WN c₂.abs
  let δ := -(p₀ q₀)
  let M := |p₁ q₁|+|p₂ q₂|
  have δ₀ : 0<δ := neg_pos.mpr (cone q₀ h₀)
  have M₀ : 0≤M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let b (p : C) (z : ℝ×ℝ) : ℝ×C := (z.2,P.eval z.1 p)
  have S (p : C) : ContMDiff Icurve J ∞ (b p) := by
    have pf : ContMDiff Icurve RModel ∞ (fun z : ℝ×ℝ=>z.1) := contMDiff_iff_contDiff.mpr contDiff_fst
    have ps : ContMDiff Icurve RModel ∞ (fun z : ℝ×ℝ=>z.2) := contMDiff_iff_contDiff.mpr contDiff_snd
    exact ps.prodMk (PS.comp (pf.prodMk contMDiff_const))
  let O (p : C) : Opens (ℝ×ℝ) := ⟨(b p) ⁻¹' (U:Set (ℝ×C)),U.isOpen.preimage (S p).continuous⟩
  have xd (p : C) (θ r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
      let Db : (ℝ×ℝ)→L[ℝ]SpaceModel := mfderiv Icurve CutModel (D∘b p) (θ,r)
      Db (1,0)=G (r,P.eval θ p) ∧ Db (0,1)=R (r,P.eval θ p) := by
    let q := (r,P.eval θ p)
    let v := fun a : ℝ=>P.eval a p
    have vs : ContMDiff RModel I ∞ v := PS.comp (contMDiff_id.prodMk contMDiff_const)
    have vD : MDifferentiableAt RModel I v θ := vs.contMDiffAt.mdifferentiableAt (by simp)
    have fstD : HasMFDerivAt Icurve RModel (fun z : ℝ×ℝ=>z.1) (θ,r) (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
      (hasFDerivAt_fst (p:=(θ,r))).hasMFDerivAt
    have sndD : HasMFDerivAt Icurve RModel (fun z : ℝ×ℝ=>z.2) (θ,r) (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      (hasFDerivAt_snd (p:=(θ,r))).hasMFDerivAt
    have line := vD.hasMFDerivAt.comp (θ,r) fstD
    have D_b : HasMFDerivAt Icurve J (b p) (θ,r)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((mfderiv RModel I v θ).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ))) :=
      sndD.prodMk line
    have D_D : MDifferentiableAt J CutModel D q :=
      (DS.contMDiffAt (U.isOpen.mem_nhds (all r (P.eval θ p) hr))).mdifferentiableAt (by simp)
    have hD : HasMFDerivAt J CutModel D (b p (θ,r)) (K q) := D_D.hasMFDerivAt
    have hcomp := (hD.comp (θ,r) D_b).mfderiv
    dsimp only
    erw [hcomp]
    change (K q (0,mfderiv RModel I v θ (1:ℝ))=G q) ∧ (K q (1,mfderiv RModel I v θ 0)=R q)
    rw [actualBand_shifted_phase_derivative P PS p θ,map_zero]
    exact ⟨rfl,rfl⟩
  let F : C30RLead14FilledPhysicalBand A h Z C :=
    { point := fun p=>D∘b p
      room := O
      domain := fun p θ r hr=>all r (P.eval θ p) hr
      smooth := fun p=>(DS.of_le (by simp)).comp ((S p).contMDiffOn.of_le (by simp)) (fun _ X=>X)
      speed := m
      speedC := mC
      δ := δ
      M := M
      δ0 := δ₀
      M0 := M₀
      truePrices := by
        intro p θ r hr
        obtain ⟨ha,hb⟩ := xd p θ r hr
        dsimp only
        erw [ha,hb]
        let q : ℝ×C := (r,P.eval θ p)
        have inW : q∈W := ⟨hr,mem_univ _⟩
        change p₀ q≤ -δ ∧ |p₁ q|≤M ∧ p₂ q≤M
        refine ⟨?_,?_,?_⟩
        · rw [show -δ=p₀ q₀ from neg_neg _]
          exact G₀ inW
        · exact (G₁ inW).trans (le_add_of_nonneg_right (abs_nonneg _))
        · exact (le_abs_self _).trans ((G₂ inW).trans (le_add_of_nonneg_left (abs_nonneg _))) }
  exact ⟨F,rfl,rfl⟩

end PhysicalArbitraryAngularModel

variable {Q A J C E : Type*} [TopologicalSpace Q]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : Q→ℝ}
variable [TopologicalSpace C] [ChartedSpace E C] [Nonempty C] [CompactSpace C]
variable [IsManifold (𝓘(ℝ,E)) ∞ C]
local notation "Iang" => (𝓘(ℝ,E))
local notation "Iband" => (RModel.prod Iang)

/-- On the actual filled manifold, a genuine signed collar and its
original angular action produce the full continuous radial path
book. No separately assumed continuity of the intrinsically
written ADM slots is used: the centered atlas may change inside
the band. Each scalar is read from three curves in the same
physical end coordinates and the original cutoff tensor itself. -/
theorem c30rTod5_the_actual_signed_end_band_automatically_has_the_whole_native_path_book_from_its_own_timelike_phase
    (B : ActualPhysicalDoubleChartCover d A SpaceModel)
    {S : Set ℝ} (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) B S)
    (s : ℝ) (hs : s∈S) :
    let X := ActualFillingDouble d
    let _ : ChartedSpace SpaceModel X := B.sameChartedSpace d
    ∀ (a : X→ℝ) (h : ActualFillingWrittenSpatialBlock X) (Z : (p : X)→ActualFillingWrittenVector p),
    (∀ i p,p∈(B.chart i).source→∀ u v : ℝ×SpaceModel,
      let K := mfderiv CutModel (𝓘(ℝ,SpaceModel)) (B.chart i) p
      filledADMShiftPair (a p) (h p) (Z p) 1 u v =
        actualFillingPair4 (W.actualTensor s i (B.chart i p))
          (actualAxisRepack.symm (u.1,K u.2)) (actualAxisRepack.symm (v.1,K v.2))) →
    ∀ (P : StationaryFlow C) (PS : ContMDiff Iband Iang ∞ (fun z : ℝ×C=>P.eval z.1 z.2))
      (D : ℝ×C→X) (U : TopologicalSpace.Opens (ℝ×C))
      (all : Icc (0:ℝ) 1×ˢ(univ : Set C)⊆U) (DS : ContMDiffOn Iband CutModel ∞ D U)
      (m : ℝ→ℝ) (ms : ContDiff ℝ ∞ m),
    let Y (y : C) : E := mfderiv RModel Iang (fun t : ℝ=>P.eval t y) 0 (1:ℝ)
    let V (z : ℝ×C) : SpaceModel := (-m z.1) • (mfderiv Iband CutModel D z (0,Y z.2))
    (∀ q∈Icc (0:ℝ) 1×ˢ(univ : Set C),
      filledADMShiftPair (a (D q)) (h (D q)) (Z (D q)) 1 (1,V q) (1,V q)<0) →
    ∃ F : C30RLead14FilledPhysicalBand a h Z C,
      F.point=(fun y z=>D (z.2,P.eval z.1 y)) ∧ F.speed=m := by
  classical
  intro X inst a h Z tensor P PS D U all DS m ms Y V timelike
  letI : ChartedSpace SpaceModel X := inst
  letI : IsManifold CutModel ∞ X := B.sameDoubleIsManifold d
  let K (q : ℝ×C) : (ℝ×E)→L[ℝ]SpaceModel := mfderiv Iband CutModel D q
  let R (q : ℝ×C) := K q (1,0)
  let L (b : ℝ) (q : ℝ×C) : ℝ×SpaceModel := (1,V q+b • R q)
  let O := Icc (0:ℝ) 1×ˢ(univ : Set C)
  let Qr (b : ℝ) (q : ℝ×C) := filledADMShiftPair (a (D q)) (h (D q)) (Z (D q)) 1 (L b q) (L b q)
  have curve (b : ℝ) : ContinuousOn (Qr b) O := by
    intro q qO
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
    have c := actualBand_parameter_derivative_continuous f (w ⁻¹' U') (Uo.preimage ws.continuous) fs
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
        rfl
      change fderiv ℝ (fun t : ℝ=>f (z,t)) 0 (1:ℝ)=_
      have read' := DFunLike.congr_fun out (1:ℝ)
      change fderiv ℝ (fun t : ℝ=>f (z,t)) 0 1 =
        (mfderiv CutModel (𝓘(ℝ,SpaceModel)) e (D z)) (K z ((F.prod ((mfderiv RModel Iang v 0).comp G)) 1)) at read'
      rw [I₁,I₂] at read'
      exact read'
    let vec := fun z : ℝ×C=>actualAxisRepack.symm ((1:ℝ),r z)
    let T := fun z : ℝ×C=>W.actualTensor s i ((e∘D) z)
    have vc : ContinuousOn vec U' := actualAxisRepack.symm.continuous.comp_continuousOn (continuousOn_const.prodMk cd)
    have tc (l k : Ix4) : ContinuousOn (fun z=>T z l k) U' :=
      ((W.glued_joint_within i l k).continuousOn.comp (continuousOn_const.prodMk ec)
        (fun z H=>⟨hs,e.map_source H.2⟩))
    have pC : ContinuousOn (fun z=>actualFillingPair4 (T z) (vec z) (vec z)) U' := by
      unfold actualFillingPair4
      have eC (k : Ix4) : ContinuousOn (fun z=>vec z k) U' := ((show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4=>ℝ) k).continuous).comp_continuousOn vc
      exact continuousOn_finset_sum _ (fun l _=>(continuousOn_finset_sum _ (fun k _=>(tc l k).mul (eC k))).mul (eC l))
    have eq : EqOn (Qr b) (fun z=>actualFillingPair4 (T z) (vec z) (vec z)) U' := by
      intro z hz
      have e₁ := tensor i (D z) hz.2 (L b z) (L b z)
      dsimp only at e₁
      simpa only [Qr,T,vec,Function.comp_apply,L,par z hz] using e₁
    exact ((pC.congr eq).continuousAt (Uo.mem_nhds qU)).continuousWithinAt
  let p₀ (q : ℝ×C) := filledADMShiftPair (a (D q)) (h (D q)) (Z (D q)) 1 (1,V q) (1,V q)
  let p₁ (q : ℝ×C) := h (D q) (V q+Z (D q)) (R q)+h (D q) (R q) (V q+Z (D q))
  let p₂ (q : ℝ×C) := h (D q) (R q) (R q)
  have poly (b : ℝ) (q : ℝ×C) : Qr b q=p₀ q+b*p₁ q+b^2*p₂ q := by
    unfold Qr L p₀ p₁ p₂ filledADMShiftPair
    simp only [Prod.fst,Prod.snd,mul_one,one_mul,one_smul]
    rw [show V q+b • R q+Z (D q)=(V q+Z (D q))+b • R q from add_right_comm _ _ _]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have c₀ : ContinuousOn p₀ O := (curve 0).congr (fun q _=>by simpa using (poly 0 q).symm)
  have c₁ : ContinuousOn p₁ O :=
    (((curve 1).sub (curve (-1))).div_const 2).congr (fun q _=>by
      change p₁ q=(Qr 1 q-Qr (-1) q)/2
      rw [poly 1 q,poly (-1) q]
      ring)
  have c₂ : ContinuousOn p₂ O :=
    ((((curve 1).add (curve (-1))).sub (continuousOn_const.mul (curve 0))).div_const 2).congr
      (fun q _=>by
        change p₂ q=(Qr 1 q+Qr (-1) q-2*Qr 0 q)/2
        rw [poly 1 q,poly (-1) q,poly 0 q]
        ring)
  exact actualBand_physical_prices_any_angular_model
    a h Z P PS D U (fun r y h=>all ⟨h,mem_univ _⟩) DS m ms.continuous c₀ c₁ c₂ timelike

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_signed_end_band_automatically_has_the_whole_native_path_book_from_its_own_timelike_phase
