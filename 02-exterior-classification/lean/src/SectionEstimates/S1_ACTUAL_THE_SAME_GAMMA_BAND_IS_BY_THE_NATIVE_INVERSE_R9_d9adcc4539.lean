import TOD4_TOD5_S1_ACTUAL_GAMMA_PAYS_ONE_CLOSED_HEIGHT_BAND_WITH_ITS_TRUE_OLD_SIDES_AND_NATIVE_CLOCK_R3
import TOD4_TOD5_S1_ACTUAL_THE_SAME_VISIBLE_COPIED_BAND_DESCENDS_A_SINGLE_CONTINUOUS_NEW_SIDE_CLOCK_TO_THE_ORIGINAL_DOC_R2


namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 35000000 in
/-- Physically descend the two heights in the band of the true
compact Gamma. Openness does not assume an arbitrary extension
of the old height or first clock. Near each exterior point it
is checked in that point's genuine physical product inverse,
where the open positive gap, interior base and small clock
difference are simultaneous open conditions. Both continuous
physical clocks read the same copied point. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_same_true_Gamma_opens_its_DOC_band_and_descends_the_old_and_new_heights_together
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    let G := B.catalogue.data.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let P := G.π∘(Subtype.val : G.Q→M)
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := p '' (Subtype.val ⁻¹' E)
    let τ := B.catalogue.data.τ
    let Y : Set (Quotient T) := G.W∩closure D
    let old := fun y : Y=>τ (G.Γ y).val
    ∀ (L V : Set (Quotient T)),IsCompact L→L⊆G.W→IsOpen V→V⊆L→
      ∃ ρ>0,∀ (r : ℝ), (0 < r) → (r ≤ ρ) → ∀ (new : Y→ℝ), Continuous new →
        ∃ (R : Set H.outside) (base : R→Y) (time : R→ℝ)
          (lift : R→G.U),
          IsOpen R∧Continuous base∧Continuous time∧
          Continuous (fun z : R=>time z-old (base z))∧
          Continuous (fun z : R=>time z-new (base z))∧
          (∀ v : H.outside,v∈R↔
            ∃ (z : G.U) (y : Y),p z=y.val∧y.val∈V∧z.val∈E∧
              |τ z.val-old y|<r∧P z.val=v.val)∧
          (∀ z : R,p (lift z)=(base z).val∧(base z).val∈V∧(lift z).val∈E∧
            time z=τ (lift z).val∧|time z-old (base z)|<r∧P (lift z).val=z.val.val)∧
          (∀ z : R,(time z-old (base z)<0↔z.val∈sides.past)∧
            (0<time z-old (base z)↔z.val∈sides.future)∧
            (time z=old (base z)↔z.val∈H.cutComponent x.val)) ∧
          ∀ z : R,
            ∃ (m : M) (e : OpenPartialHomeomorph (Quotient T) SpaceModel)
              (F : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel),
              let a := extChartAt STModel m
              let q (u : H.outside) := F.symm (a u.val)
              z.val.val∈a.source∧a z.val.val∈F.target∧(q z.val)∈F.source∧
              ContDiffAt ℝ ∞ F.symm (a z.val.val) ∧
              ContDiffAt ℝ ∞ F (q z.val) ∧
              ChartTimelike (coordTensor H.g m) (writtenTime H.timeDirection m) (a z.val.val)
                (fderiv ℝ F (q z.val) (1,0)) ∧
              (∀ᶠ u in 𝓝 z, (base u).val=e.symm (q u.val).2∧time u=(q u.val).1) := by
  classical
  intro G T p P E D τ Y old L V LC LG Vo VL
  obtain ⟨ρ,ρ₀,rooms⟩ :=
    B.actual_the_same_compact_gamma_band_reads_its_original_DOC_signs_and_each_true_native_inverse L LC LG
  refine ⟨ρ,ρ₀,?_⟩
  intro r _r₀ rρ new newC
  let R : Set H.outside := {v |
    ∃ (z : G.U) (y : Y),p z=y.val∧y.val∈V∧z.val∈E∧|τ z.val-old y|<r∧P z.val=v.val}
  let lift (v : R) : G.U := Classical.choose v.property
  let base (v : R) : Y := Classical.choose (Classical.choose_spec v.property)
  let time (v : R) : ℝ := τ (lift v).val
  have read (v : R) : p (lift v)=(base v).val∧(base v).val∈V∧(lift v).val∈E∧
      time v=τ (lift v).val∧|time v-old (base v)|<r∧P (lift v).val=v.val.val := by
    obtain ⟨p₀,v₀,e₀,dt,pr⟩ := Classical.choose_spec (Classical.choose_spec v.property)
    exact ⟨p₀,v₀,e₀,rfl,dt,pr⟩
  have unique (v : R) (z : G.U) (y : Y)
      (py : p z=y.val) (eZ : z.val∈E) (pz : P z.val=v.val.val) :
      lift v=z∧base v=y∧time v=τ z.val := by
    have be := B.actual_the_same_authentic_native_buffer_descends_the_open_DOC_and_keeps_its_own_compact_band_limits.1
    let l : E := ⟨(lift v).val,(read v).2.2.1⟩
    let k : E := ⟨z.val,eZ⟩
    have eq : l=k := be.injective (Subtype.ext ((read v).2.2.2.2.2.trans pz.symm))
    have eqQ : (lift v).val=z.val := congrArg (fun t : E=>t.val) eq
    have q : lift v=z := Subtype.ext eqQ
    exact ⟨q,Subtype.ext ((read v).1.symm.trans (q.symm ▸ py)),congrArg (τ∘Subtype.val) q⟩
  have Eo : IsOpen E := G.D₀_open.preimage continuous_subtype_val
  have Do : IsOpen D := G.quo.isOpenMap _ (Eo.preimage continuous_subtype_val)
  have hC : Continuous old :=
    B.catalogue.data.actual_old_clock_reads_one_continuous_height_on_the_same_closed_visible_base
  have physicalRoom (v : R) :
      ∃ (m : M) (e : OpenPartialHomeomorph (Quotient T) SpaceModel)
        (F : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel),
        let a := extChartAt STModel m
        let q (u : H.outside) := F.symm (a u.val)
        let b (u : H.outside) := e.symm (q u).2
        let t (u : H.outside) := (q u).1
        v.val.val∈a.source∧a v.val.val∈F.target∧(q v.val)∈F.source∧
        ContDiffAt ℝ ∞ F.symm (a v.val.val) ∧
        ContDiffAt ℝ ∞ F (q v.val) ∧
        ChartTimelike (coordTensor H.g m) (writtenTime H.timeDirection m) (a v.val.val)
          (fderiv ℝ F (q v.val) (1,0)) ∧
        ContinuousAt b v.val∧ContinuousAt t v.val∧
        (∀ᶠ u in 𝓝 v.val,∃ U : u∈R, (base ⟨u,U⟩).val=b u ∧ time ⟨u,U⟩=t u) := by
    obtain ⟨yEq,yV,zE,_,close,zP⟩ := read v
    let y := base v
    let z := lift v
    have yD : y.val∈D := ⟨z,zE,yEq⟩
    obtain ⟨e,W,N,A,No,yN,NW,We,oldRead,_,all⟩ := rooms y (VL yV)
    let F := A.F
    let a := extChartAt STModel A.m
    let c (u : H.outside) := a u.val
    let q (u : H.outside) := F.symm (c u)
    let b (u : H.outside) := e.symm (q u).2
    let t (u : H.outside) := (q u).1
    obtain ⟨src,Qsrc,usrc,eq,_,si,vis,_⟩ := all z yEq (close.le.trans rρ)
    change |τ z.val-old y|<r at close
    have xa : v.val.val∈a.source := zP ▸ usrc
    have Qeq : q v.val=(τ z.val,e y.val) := by
      change F.symm (a v.val.val)=(τ z.val,e y.val)
      rwa [←zP]
    have qS : q v.val∈W.J×ˢA.Z := Qeq.symm ▸ src
    have qFS : q v.val∈F.source := Qeq.symm ▸ Qsrc
    have qt : c v.val∈F.target := by
      change a v.val.val∈F.target
      rw [←zP,←eq]
      exact F.map_source Qsrc
    have cC : ContinuousAt c v.val :=
      ((continuousOn_extChartAt A.m).continuousAt ((isOpen_extChartAt_source A.m).mem_nhds xa)).comp
        continuous_subtype_val.continuousAt
    have qC : ContinuousAt q v.val :=
      (F.continuousOn_symm.continuousAt (F.open_target.mem_nhds qt)).comp cC
    have ea : (q v.val).2∈e.target := A.ZE qS.2
    have q₂C : ContinuousAt (fun u : H.outside=>(q u).2) v.val := qC.snd
    have bC : ContinuousAt b v.val := by
      change Tendsto (e.symm∘(fun u : H.outside=>(q u).2)) (𝓝 v.val) (𝓝 (b v.val))
      exact (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds ea)).tendsto.comp q₂C.tendsto
    have tC : ContinuousAt t v.val := qC.fst
    have by0 : b v.val=y.val := by
      change e.symm (q v.val).2=y.val
      rw [Qeq,e.left_inv (We (NW yN))]
    have oC : ContinuousAt W.h y.val :=
      (W.hC.mono (show D∩N⊆closure D∩W.O from fun _ U=>⟨subset_closure U.1,NW U.2⟩)).continuousAt
        ((Do.inter No).mem_nhds ⟨yD,yN⟩)
    have g₀ : A.lo (q v.val).2<t v.val := by
      have gap := (vis.mp zE).2.1
      change A.lo (e y.val)<τ z.val at gap
      change A.lo (q v.val).2<(q v.val).1
      rw [Qeq]
      exact gap
    have g₁ : t v.val<A.hi (q v.val).2 := by
      have gap := (vis.mp zE).2.2
      change τ z.val<A.hi (e y.val) at gap
      change (q v.val).1<A.hi (q v.val).2
      rw [Qeq]
      exact gap
    have loC : ContinuousAt (fun u : H.outside=>A.lo (q u).2) v.val := by
      change Tendsto (A.lo∘(fun u : H.outside=>(q u).2)) (𝓝 v.val) (𝓝 (A.lo (q v.val).2))
      exact (A.lo_smooth.continuousOn.continuousAt (A.Zo.mem_nhds qS.2)).tendsto.comp q₂C.tendsto
    have hiC : ContinuousAt (fun u : H.outside=>A.hi (q u).2) v.val := by
      change Tendsto (A.hi∘(fun u : H.outside=>(q u).2)) (𝓝 v.val) (𝓝 (A.hi (q v.val).2))
      exact (A.hi_smooth.continuousOn.continuousAt (A.Zo.mem_nhds qS.2)).tendsto.comp q₂C.tendsto
    have gap0 : ∀ᶠ u in 𝓝 v.val,A.lo (q u).2<t u := loC.eventually_lt tC g₀
    have gap1 : ∀ᶠ u in 𝓝 v.val,t u<A.hi (q u).2 := tC.eventually_lt hiC g₁
    have bY : b v.val∈D∩(V∩N) := by rw [by0]; exact ⟨yD,yV,yN⟩
    have bYN : ∀ᶠ u in 𝓝 v.val,b u∈D∩(V∩N) :=
      bC.tendsto ((Do.inter (Vo.inter No)).mem_nhds bY)
    have close0 : |t v.val-W.h (b v.val)|<r := by
      change |(q v.val).1-W.h (b v.val)|<r
      rw [Qeq,by0,←oldRead _ yN]
      exact close
    have o' : ContinuousAt (fun u=>W.h (b u)) v.val := (by0.symm ▸ oC).comp bC
    have closeN : ∀ᶠ u in 𝓝 v.val,|t u-W.h (b u)|<r :=
      (tC.sub o').abs.eventually_lt continuousAt_const close0
    have caN : ∀ᶠ u in 𝓝 v.val,u.val∈a.source :=
      continuous_subtype_val.continuousAt.tendsto ((isOpen_extChartAt_source A.m).mem_nhds xa)
    have ftN : ∀ᶠ u in 𝓝 v.val,c u∈F.target := cC.tendsto (F.open_target.mem_nhds qt)
    have qtN : ∀ᶠ u in 𝓝 v.val,q u∈W.J×ˢA.Z := qC.tendsto ((W.Jo.prod A.Zo).mem_nhds qS)
    have near : ∀ᶠ u in 𝓝 v.val,∃ U : u∈R, (base ⟨u,U⟩).val=b u∧time ⟨u,U⟩=t u := by
      filter_upwards [bYN,closeN,caN,ftN,qtN,gap0,gap1] with u Bu du au Fu qu lo hi
      let y' : Y := ⟨b u,LG (VL Bu.2.1),subset_closure Bu.1⟩
      have yO : y'.val∈W.O := NW Bu.2.2
      have ey : e y'.val=(q u).2 := e.right_inv (A.ZE qu.2)
      have cell : t u∈Ioo (W.lo y'.val) (W.hi y'.val) := by
        rw [(A.ends y'.val).1,(A.ends y'.val).2,ey]
        exact ⟨lo,hi⟩
      obtain ⟨atU,atT,atR,mv⟩ := W.motion y'.val yO (t u) qu.1
      let u' : G.U := ⟨W.f (t u) y'.val,atU⟩
      obtain ⟨earlier,readPast⟩ := W.repr y'.val yO
      let anc : G.U := ⟨W.f W.a y'.val,earlier⟩
      have qAnc : p anc=y'.val := readPast
      have qRel : p anc=p u' := Quotient.sound (show T.r anc u' from ⟨t u-W.a,atR,mv⟩)
      have ey' : p u'=y'.val := qRel.symm.trans qAnc
      have u'E : u'.val∈E := ((W.positive _ ⟨Bu.1,yO⟩).2.1 _ qu.1).mp cell
      have atT' : τ u'.val=t u := atT
      have old' : old y'=W.h (b u) := oldRead y' Bu.2.2
      have URe : |τ u'.val-old y'|<r := by
        rw [atT',old']
        exact du
      obtain ⟨_,_,written,AQ,_⟩ := A.native (q u) qu
      change F (q u)=a (P u'.val) at written
      change P u'.val∈a.source at AQ
      have pv : P u'.val=u.val :=
        (a.injOn AQ au) (written.symm.trans (F.right_inv Fu))
      have U : u∈R := ⟨u',y',ey',Bu.2.1,u'E,URe,pv⟩
      obtain ⟨_,yb,tc⟩ := unique ⟨u,U⟩ u' y' ey' u'E pv
      exact ⟨U,congrArg Subtype.val yb,tc.trans atT'⟩
    have CFinv : ContDiffAt ℝ ∞ F.symm (a v.val.val) := zP ▸ si
    obtain ⟨_,Fs,_,_,w,dw,future⟩ := A.native (q v.val) qS
    have Df := (Fs.differentiableAt (by simp)).hasFDerivAt
    let aLine (s : ℝ) : ℝ×SpaceModel := (s,(q v.val).2)
    have leg : HasDerivAt aLine (1,0) (q v.val).1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have DF : HasDerivAt (fun s=>F (s,(q v.val).2)) (fderiv ℝ F (q v.val) (1,0)) (q v.val).1 := by
      change HasFDerivAt F (fderiv ℝ F (q v.val)) (aLine (q v.val).1) at Df
      exact Df.comp_hasDerivAt _ leg
    have vf : fderiv ℝ F (q v.val) (1,0)=w := DF.unique dw
    have Pz : P z.val=v.val.val := zP
    have Fq : F (q v.val)=a v.val.val := by
      calc
        F (q v.val)=F (τ z.val,e y.val) := congrArg F Qeq
        _=a (P z.val) := eq
        _=a v.val.val := congrArg a Pz
    have actualFuture : ChartTimelike (coordTensor H.g A.m) (writtenTime H.timeDirection A.m) (a v.val.val)
        (fderiv ℝ F (q v.val) (1,0)) := by
      rw [←Fq,vf]
      exact future
    exact ⟨A.m,e,F,xa,qt,qFS,CFinv,Fs,actualFuture,bC,tC,near⟩
  have RO : IsOpen R := isOpen_iff_mem_nhds.mpr fun v Vv=>by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,near⟩ := physicalRoom ⟨v,Vv⟩
    filter_upwards [near] with u U
    exact U.choose
  have bC : Continuous base := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    apply continuous_iff_continuousAt.mpr
    intro v
    obtain ⟨m,e,F,_,_,_,_,_,_,bc,_,near⟩ := physicalRoom v
    let a := extChartAt STModel m
    let q (u : H.outside) := F.symm (a u.val)
    let b (u : H.outside) := e.symm (q u).2
    have C : ContinuousAt (b∘(Subtype.val : R→H.outside)) v := bc.comp continuous_subtype_val.continuousAt
    apply C.congr
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually near] with u U
    obtain ⟨_,E,_⟩ := U
    exact E.symm
  have tC : Continuous time := by
    apply continuous_iff_continuousAt.mpr
    intro v
    obtain ⟨m,_,F,_,_,_,_,_,_,_,tc,near⟩ := physicalRoom v
    let a := extChartAt STModel m
    let t (u : H.outside) := (F.symm (a u.val)).1
    have C : ContinuousAt (t∘(Subtype.val : R→H.outside)) v := tc.comp continuous_subtype_val.continuousAt
    apply C.congr
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually near] with u U
    obtain ⟨_,_,E⟩ := U
    exact E.symm
  refine ⟨R,base,time,lift,RO,bC,tC,tC.sub (hC.comp bC),tC.sub (newC.comp bC),
    (fun _=>Iff.rfl),read,?_,?_⟩
  · intro v
    obtain ⟨yEq,yV,zE,te,close,zP⟩ := read v
    obtain ⟨_,_,_,_,_,_,_,_,_,_,all⟩ := rooms (base v) (VL yV)
    have bound : |τ (lift v).val-old (base v)|≤ρ := by
      rw [←te]
      exact close.le.trans rρ
    let u : H.outside := ⟨P (lift v).val,B.outside zE⟩
    have A : (τ (lift v).val-old (base v)<0↔u∈sides.past)∧
        (0<τ (lift v).val-old (base v)↔u∈sides.future)∧
        (τ (lift v).val=old (base v)↔u∈H.cutComponent x.val) :=
      (all (lift v) yEq bound).2.2.2.2.2.2.2 zE
    have phys : u=v.val := Subtype.ext zP
    rwa [te,←phys]
  · intro v
    obtain ⟨m,e,F,Sr,Tar,Sq,Si,Sf,future,_,_,near⟩ := physicalRoom v
    refine ⟨m,e,F,Sr,Tar,Sq,Si,Sf,future,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually near] with u U
    obtain ⟨_,Ub,Ut⟩ := U
    exact ⟨Ub,Ut⟩

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_same_true_Gamma_opens_its_DOC_band_and_descends_the_old_and_new_heights_together
