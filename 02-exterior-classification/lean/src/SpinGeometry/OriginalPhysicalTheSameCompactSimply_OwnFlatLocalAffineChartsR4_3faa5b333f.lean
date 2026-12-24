import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Topology.Instances.Real.Lemmas

/-! This is the global continuation step for the *same* compact native
angular surface. Its local flat charts are actual open partial homeomorphisms.
The source only asks that the genuine changes are affine as germs; a
discrete affine continuation covering and its identity lift are constructed
from those germs. The developing map is locally open and cannot have
nonempty compact image in the plane. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Metric Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

abbrev OriginalFlatAngularPlane := ℝ×ℝ
local notation "E" => OriginalFlatAngularPlane

private def isPhysicalGlobalAffineChartChange (A : E ≃ₜ E) : Prop :=
  ∃ L : E→L[ℝ]E,∀ z,A z=L z+A 0

private theorem physical_global_affine_id : isPhysicalGlobalAffineChartChange (Homeomorph.refl E) :=
  ⟨ContinuousLinearMap.id ℝ E,fun z=>by simp⟩

private theorem physical_global_affine_comp {A B : E≃ₜ E}
    (hA : isPhysicalGlobalAffineChartChange A) (hB : isPhysicalGlobalAffineChartChange B) :
    isPhysicalGlobalAffineChartChange (A.trans B) := by
  obtain ⟨L,a⟩ := hA
  obtain ⟨P,b⟩ := hB
  refine ⟨P.comp L,?_⟩
  intro z
  change B (A z)=P (L z)+B (A 0)
  calc
    _=P (A z)+B 0 := b _
    _=P (L z)+P (A 0)+B 0 := by rw [a z,map_add]
    _=_ := by rw [b (A 0),add_assoc]

private theorem true_affine_plane_maps_equal_on_any_nonempty_open_piece_are_the_same
    {A B : E≃ₜ E} (hA : isPhysicalGlobalAffineChartChange A)
    (hB : isPhysicalGlobalAffineChartChange B)
    {U : Set E} (op : IsOpen U) {x : E} (hx : x∈U) (g : EqOn A B U) : A=B := by
  obtain ⟨L,a⟩ := hA
  obtain ⟨M,b⟩ := hB
  have atX := g hx
  obtain ⟨ε,ep,inside⟩ := Metric.isOpen_iff.mp op x hx
  have sameLinear (v : E) : L v=M v := by
    let δ := ε/(2*(‖v‖+1))
    have denom : 0<2*(‖v‖+1) := by positivity
    have dp : 0<δ := div_pos ep denom
    have tt : δ*‖v‖<ε := calc
      _<δ*(2*(‖v‖+1)) := mul_lt_mul_of_pos_left (by linarith [norm_nonneg v]) dp
      _=ε := div_mul_cancel₀ _ denom.ne'
    have near : x+δ•v∈U := by
      apply inside
      change dist (x+δ•v) x<ε
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos dp]
      exact tt
    have ax : A (x+δ•v)-A x=δ•L v := by rw [a (x+δ•v),a x,map_add,map_smul]; abel
    have bx : B (x+δ•v)-B x=δ•M v := by rw [b (x+δ•v),b x,map_add,map_smul]; abel
    have delta : δ•L v=δ•M v := calc
      _=A (x+δ•v)-A x := ax.symm
      _=B (x+δ•v)-B x := by rw [g near,atX]
      _=_ := bx
    have unscale := congrArg (fun v : E=>δ⁻¹•v) delta
    simpa only [smul_smul,inv_mul_cancel₀ dp.ne',one_smul] using unscale
  have z₀ : A 0=B 0 := by
    rw [a x,b x,sameLinear x] at atX
    exact add_left_cancel atX
  apply Homeomorph.ext
  intro z
  rw [a,b,sameLinear,z₀]

variable {X : Type*} [TopologicalSpace X]

private theorem true_affine_plane_maps_equal_on_one_original_chart_germ_are_the_same
    (c : OpenPartialHomeomorph X E) {x : X} (hx : x∈c.source)
    {A B : E≃ₜ E} (hA : isPhysicalGlobalAffineChartChange A) (hB : isPhysicalGlobalAffineChartChange B)
    (g : (fun y=>A (c y)) =ᶠ[𝓝 x] fun y=>B (c y)) : A=B := by
  obtain ⟨U,inside,op,xx⟩ := mem_nhds_iff.mp g
  let V := c.target ∩ c.symm ⁻¹' U
  have uv : IsOpen V := c.symm.continuousOn.isOpen_inter_preimage c.open_target op
  have cv : c x∈V := ⟨c.map_source hx,by change c.symm (c x)∈U; rwa [c.left_inv hx]⟩
  refine true_affine_plane_maps_equal_on_any_nonempty_open_piece_are_the_same hA hB uv cv ?_
  intro z hz
  have pos : A (c (c.symm z))=B (c (c.symm z)) := inside hz.2
  rwa [c.right_inv hz.1] at pos

/-- The model chart may be chosen separately at each *actual* point, but
its changes are read on the original base, not on a replacement surface. -/
structure ActualNativeAngularLocallyAffineChartAtlas (X : Type*) [TopologicalSpace X] where
  chart : X→OpenPartialHomeomorph X E
  centred : ∀ i,i∈(chart i).source
  affineGerm : ∀ i j x,x∈(chart i).source∩(chart j).source →
    ∃ A : E≃ₜ E,(∃ L : E→L[ℝ]E,∀ z,A z=L z+A 0) ∧
      (chart j : X→E) =ᶠ[𝓝 x] fun y=>A (chart i y)

theorem ActualNativeAngularLocallyAffineChartAtlas.actual_original_developing_map_has_the_same_open_chart_germ_everywhere
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    (A : ActualNativeAngularLocallyAffineChartAtlas X) (anchor : X) :
    ∃ f : X→E,∀ i x,x∈(A.chart i).source→
      ∃ F : E≃ₜ E, f =ᶠ[𝓝 x] fun y=>F (A.chart i y) := by
  classical
  let U (i : X) := (A.chart i).source
  let P (i j x : X) : E≃ₜ E :=
    if h : x∈U i∩U j then Classical.choose (A.affineGerm i j x h) else Homeomorph.refl E
  have pa (i j x : X) (h : x∈U i∩U j) : isPhysicalGlobalAffineChartChange (P i j x) := by
    dsimp [P]
    rw [dite_eq_left h]
    exact (Classical.choose_spec (A.affineGerm i j x h)).1
  have germ (i j x : X) (h : x∈U i∩U j) :
      (A.chart j : X→E) =ᶠ[𝓝 x] fun y=>P i j x (A.chart i y) := by
    dsimp only [P]
    rw [dite_eq_left h]
    exact (Classical.choose_spec (A.affineGerm i j x h)).2
  have self (i x : X) (hx : x∈U i) : P i i x=Homeomorph.refl E :=
    true_affine_plane_maps_equal_on_one_original_chart_germ_are_the_same (A.chart i) hx
      (pa i i x ⟨hx,hx⟩) physical_global_affine_id (germ i i x ⟨hx,hx⟩).symm
  have comp (i j k x : X) (hx : x∈U i∩U j∩U k) : (P i j x).trans (P j k x)=P i k x := by
    have a := germ i j x hx.1
    have b := germ j k x ⟨hx.1.2,hx.2⟩
    have d := germ i k x ⟨hx.1.1,hx.2⟩
    apply true_affine_plane_maps_equal_on_one_original_chart_germ_are_the_same (A.chart i) hx.1.1
      (physical_global_affine_comp (pa i j x hx.1) (pa j k x ⟨hx.1.2,hx.2⟩)) (pa i k x ⟨hx.1.1,hx.2⟩)
    filter_upwards [a,b,d] with y h₁ h₂ h₃
    change P j k x (P i j x (A.chart i y))=P i k x (A.chart i y)
    exact (congrArg (P j k x) h₁.symm).trans (h₂.symm.trans h₃)
  have same (i j x : X) (hx : x∈U i∩U j) :
      (fun y=>P i j y) =ᶠ[𝓝 x] fun _=>P i j x := by
    obtain ⟨W,only,wo,wx⟩ := mem_nhds_iff.mp (germ i j x hx)
    filter_upwards [wo.mem_nhds wx,((A.chart i).open_source.inter (A.chart j).open_source).mem_nhds hx] with y yw hy
    apply true_affine_plane_maps_equal_on_one_original_chart_germ_are_the_same (A.chart i) hy.1
      (pa i j y hy) (pa i j x hx)
    filter_upwards [germ i j y hy,wo.mem_nhds yw] with z hz zw
    exact hz.symm.trans (only zw)
  let D := ULift.{0} (E≃ₜ E)
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let τ (i j x : X) (c : D) : D := ULift.up ((P i j x).symm.trans c.down)
  have τc (i j : X) : ContinuousOn (fun z : X×D=>τ i j z.1 z.2) ((U i∩U j)×ˢ univ) := by
    intro z hz
    have ha := (same i j z.1 hz.1).comp_tendsto
      (continuous_fst.continuousAt : ContinuousAt (fun y : X×D=>y.1) z)
    have pt : {z.2} ∈ 𝓝 z.2 := (isOpen_discrete _).mem_nhds (mem_singleton _)
    have hb := (continuous_snd.continuousAt : ContinuousAt (fun y : X×D=>y.2) z).eventually pt
    have ee : (fun y : X×D=>τ i j y.1 y.2) =ᶠ[𝓝 z] fun _=>τ i j z.1 z.2 := by
      filter_upwards [ha,hb] with y ay by'
      change P i j y.1=P i j z.1 at ay
      change y.2=z.2 at by'
      unfold τ
      rw [ay,by']
    exact (show ContinuousAt (fun y : X×D=>τ i j y.1 y.2) z from
      tendsto_const_nhds.congr' ee.symm).continuousWithinAt
  let Z : FiberBundleCore X X D :=
    { baseSet := U
      isOpen_baseSet := fun i=>(A.chart i).open_source
      indexAt := id
      mem_baseSet_at := A.centred
      coordChange := τ
      coordChange_self := by
        intro i x hx c
        unfold τ
        rw [self i x hx]
        cases c
        rfl
      continuousOn_coordChange := τc
      coordChange_comp := by
        intro i j k x hx c
        apply ULift.ext
        apply Homeomorph.ext
        intro z
        change c.down ((P i j x).symm ((P j k x).symm z))=c.down ((P i k x).symm z)
        rw [←comp i j k x hx]
        rfl }
  have cover : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap (fun x=>⟨Z.localTriv x,A.centred x⟩)
  let seed : Z.TotalSpace := ⟨anchor,ULift.up (Homeomorph.refl E)⟩
  obtain ⟨lift,⟨_,projects⟩,_⟩ := cover.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) anchor seed rfl
  have hs (y : X) : (lift y).1=y := congrFun projects y
  let f (y : X) : E := (lift y).2.down (A.chart (lift y).1 (lift y).1)
  refine ⟨f,?_⟩
  intro i x hx
  let e := Z.localTriv i
  have use (y : X) (yi : y∈U i) : f y=(e (lift y)).2.down (A.chart i y) := by
    let m := (lift y).1
    have my : m=y := hs y
    have hm : m∈U m∩U i := ⟨A.centred m,by rw [my]; exact yi⟩
    have pt : A.chart i m=P m i m (A.chart m m) := (germ m i m hm).self_of_nhds
    have here : A.chart i y=P m i m (A.chart m m) := (congrArg (A.chart i) my.symm).trans pt
    change (lift y).2.down (A.chart m m)=
      (lift y).2.down ((P m i m).symm (A.chart i y))
    rw [here,Homeomorph.symm_apply_apply]
  have ready : lift x∈e.source := by
    rw [e.source_eq]
    change (lift x).1∈U i
    rwa [hs x]
  have ce : ContinuousAt (fun y : X=>(e (lift y)).2) x :=
    continuous_snd.continuousAt.comp
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds ready)).comp lift.continuous.continuousAt)
  have pt : {(e (lift x)).2}∈𝓝 (e (lift x)).2 :=
    (isOpen_discrete _).mem_nhds (mem_singleton _)
  refine ⟨(e (lift x)).2.down,?_⟩
  filter_upwards [ce.eventually pt,(A.chart i).open_source.mem_nhds hx] with y yf yu
  change (e (lift y)).2=(e (lift x)).2 at yf
  exact (use y yu).trans (congrArg (fun c : D=>c.down (A.chart i y)) yf)

theorem ActualNativeAngularLocallyAffineChartAtlas.no_actual_compact_simply_connected_angular_carrier_admits_such_flat_local_charts
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] [CompactSpace X] :
    ¬ Nonempty (ActualNativeAngularLocallyAffineChartAtlas X) := by
  rintro ⟨A⟩
  let b : X := Classical.choice inferInstance
  obtain ⟨f,read⟩ := A.actual_original_developing_map_has_the_same_open_chart_germ_everywhere b
  have fC : Continuous f := continuous_iff_continuousAt.mpr (fun x=>by
    obtain ⟨F,g⟩ := read x x (A.centred x)
    exact (F.continuous.continuousAt.comp ((A.chart x).continuousOn.continuousAt
      ((A.chart x).open_source.mem_nhds (A.centred x)))).congr_of_eventuallyEq g)
  have fO : IsOpenMap f := by
    intro S so
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,xs,rfl⟩
    obtain ⟨F,g⟩ := read x x (A.centred x)
    obtain ⟨W,e,wo,wx⟩ := mem_nhds_iff.mp g
    let c := A.chart x
    let V := c.target∩c.symm ⁻¹' (W∩S)
    have vo : IsOpen V := c.symm.continuousOn.isOpen_inter_preimage c.open_target (wo.inter so)
    have here : c x∈V := ⟨c.map_source (A.centred x),by
      change c.symm (c x)∈W∩S
      rw [c.left_inv (A.centred x)]
      exact ⟨wx,xs⟩⟩
    have fx : f x∈F '' V := ⟨c x,here,(e wx).symm⟩
    refine mem_of_superset ((F.isOpenMap V vo).mem_nhds fx) ?_
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨c.symm z,hz.2.2,?_⟩
    have atZ := e hz.2.1
    change f (c.symm z)=F (c (c.symm z)) at atZ
    rwa [c.right_inv hz.1] at atZ
  have ct : IsCompact (range f) := isCompact_range fC
  have op : IsOpen (range f) := by simpa only [image_univ] using fO univ isOpen_univ
  have cl : IsClopen (range f) := ⟨ct.isClosed,op⟩
  have all : range f=univ := cl.eq_univ ⟨f b,mem_range_self b⟩
  have uC : IsCompact (univ : Set E) := all ▸ ct
  have c₀ : IsCompact (Prod.fst '' (univ : Set E)) := uC.image continuous_fst
  obtain ⟨z,zup⟩ := c₀.bddAbove
  have H : z+1∈Prod.fst '' (univ : Set E) := ⟨(z+1,0),mem_univ _,rfl⟩
  have bad : z+1≤z := zup H
  linarith

#print axioms ActualNativeAngularLocallyAffineChartAtlas.actual_original_developing_map_has_the_same_open_chart_germ_everywhere
#print axioms ActualNativeAngularLocallyAffineChartAtlas.no_actual_compact_simply_connected_angular_carrier_admits_such_flat_local_charts
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
