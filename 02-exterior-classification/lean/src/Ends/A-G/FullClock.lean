import C30RSeatEndsTimeStrips
import C30RSeatEndsContinuousAverage
open Set Filter Function Topology
namespace EMClassification.C30RSeatEnds
noncomputable section

def SweptAffineSet {C:Type*}(d:ℝ→C→ℝ×ℝ):Set (ℝ×C):={w|∃t:ℝ,(d t w.2).1=w.1}
def sweptAffineMovement {C:Type*}(P:ℝ→C→C)(d:ℝ→C→ℝ×ℝ)(s:ℝ)(w:ℝ×C):ℝ×C:=
  (readLift (d s (P s w.2)) w.1,P s w.2)
def measuredSheetTimeAt {C:Type*}(P:ℝ→C→C)(d:ℝ→C→ℝ×ℝ)(δ:ℝ)(x:ℝ×C):ℝ:=
  measuredWholeTime (sweptAffineMovement P d) Prod.fst δ x

/-- Construct a shared stationary time on an entire swept sheet, not a
different time on each individual ray. It separates strictly the position
on every entire swept interval, takes every real value on each generator,
and has compact finite closed bands over the actual compact angular base. -/
theorem an_all_time_physical_affine_cocycle_with_compact_ordered_base_constructs_a_true_shared_strictly_increasing_stationary_time_and_compact_closed_bands
    {C:Type*}[TopologicalSpace C][CompactSpace C][Nonempty C]
    (P:ℝ→C→C)(pc:Continuous (fun z:ℝ×C=>P z.1 z.2))(zp:∀y,P 0 y=y)(gp:∀s t y,P (s+t) y=P s (P t y))
    (d:ℝ→C→ℝ×ℝ)(dc:Continuous (fun z:ℝ×C=>d z.1 z.2))(pos:∀s y,0<(d s y).2)(zero:∀y,d 0 y=(0,1))
    (coc:∀s t y,d (s+t) (P s y)=affinePairComposition (d s (P s y)) (d t y))
    (A:ℝ)(ap:0<A)(inc:∀s t:ℝ,A≤t-s→∀y,(d s y).1<(d t y).1):
    let G:=sweptAffineMovement P d;let Ω:=SweptAffineSet d
    ∃δ>0,let U:=measuredSheetTimeAt P d δ
      ContinuousOn U Ω ∧ (∀s w,w∈Ω→U (G s w)=U w+s) ∧
       (∀y,StrictMonoOn (fun r:ℝ=>U (r,y)) (range (fun t:ℝ=>(d t y).1))) ∧
       (∀y,Surjective (fun t:ℝ=>U ((d t y).1,y))) ∧
       (∃B≥0,∀s y,|U ((d s y).1,y)-s|≤B) ∧
       ∀lo hi:ℝ,IsCompact ((fun w:Ω=>U w.val) ⁻¹' Icc lo hi):=by
  intro G Ω
  obtain ⟨maps,za,ga,ca,_⟩:=measured_all_time_affine_cocycle_acts_continuously_on_the_entire_swept_stationary_sheet P pc zp gp d dc pos zero coc
  obtain ⟨δ,dp,_,exit⟩:=actual_swept_affine_sheet_has_a_single_cutoff_strip_and_locally_uniform_stationary_entry_and_exit_times P d dc pos zero coc A ap inc
  refine ⟨δ,dp,?_⟩
  intro U
  let g:=fun (s:ℝ)(x:Ω)=>(⟨G s x.val,maps s x.property⟩:Ω)
  let r:=fun x:Ω=>x.val.1
  have rough:Continuous (fun z:ℝ×Ω=>r (g z.1 z.2)):=
    continuous_fst.comp (ca.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have gbase(s t:ℝ)(w:ℝ×C):G (s+t) w=G s (G t w):=ga s t w
  have gt(s t:ℝ)(x:Ω):g (s+t) x=g s (g t x):=Subtype.ext (ga s t x.val)
  have strip(x:Ω):∃T:ℝ,0≤T ∧ ∀ᶠ v:Ω in 𝓝 x,(∀s,T≤s→δ<r (g s v)) ∧ ∀s,s≤ -T→ r (g s v)< -δ:=by
    obtain ⟨T,tp,h⟩:=exit x.val x.property
    exact ⟨T,tp,continuous_subtype_val.continuousAt.tendsto.eventually h⟩
  have st(x:Ω):∃T:ℝ,0≤T ∧ (∀s,T≤s→δ<r (g s x)) ∧ ∀s,s≤ -T→ r (g s x)< -δ:=by
    obtain ⟨T,p,h⟩:=strip x;exact ⟨T,p,h.self_of_nhds⟩
  have timeC:Continuous (fun x:Ω=>U x.val):=the_measured_whole_time_is_continuous_from_its_actual_locally_uniform_stationary_exit_strips g r δ dp rough strip
  have tct(x:Ω):Continuous (fun s:ℝ=>r (g s x)):=rough.comp (continuous_id.prodMk continuous_const)
  have shift(s:ℝ)(w:ℝ×C)(hw:w∈Ω):U (G s w)=U w+s:=measured_two_sided_stationary_strip_pays_its_own_whole_time_with_exact_translation g r δ dp gt tct st s ⟨w,hw⟩
  let z:C→Ω:=fun y=>⟨(0,y),0,congrArg Prod.fst (zero y)⟩
  let sweep:ℝ×C→Ω:=fun w=>⟨((d w.1 w.2).1,w.2),w.1,rfl⟩
  have zc:Continuous z:=(continuous_const.prodMk continuous_id).subtype_mk _
  have sc:Continuous sweep:=(dc.fst.prodMk continuous_snd).subtype_mk _
  have onto:Surjective sweep:=by
    intro p;obtain ⟨t,h⟩:=p.property
    exact ⟨(t,p.val.2),Subtype.ext (Prod.ext h rfl)⟩
  have counter(s:ℝ)(y:C):G s (z (P (-s) y)).val=(sweep (s,y)).val:=by
    change (readLift (d s (P s (P (-s) y))) 0,P s (P (-s) y))=((d s y).1,y)
    rw [←gp,add_neg_cancel,zp];simp [readLift]
  have shifted(s:ℝ)(y:C):U (sweep (s,y)).val=U (z (P (-s) y)).val+s:=by
    rw [←counter];exact shift s _ (z _).property
  have cZ:Continuous (fun y:C=>|U (z y).val|):=(timeC.comp zc).abs
  obtain ⟨Y,_,bound⟩:=isCompact_univ.exists_isMaxOn (s:=univ) univ_nonempty cZ.continuousOn
  let B:=|U (z Y).val|
  have bd(s:ℝ)(y:C):|U (sweep (s,y)).val-s|≤B:=by rw [shifted,add_sub_cancel_right];exact bound (mem_univ _)
  have metric(y:C):StrictMonoOn (fun p:ℝ=>U (p,y)) (range (fun t:ℝ=>(d t y).1)):=by
    intro a ha b hb ab
    let x:Ω:=⟨(a,y),ha⟩;let w:Ω:=⟨(b,y),hb⟩
    have ordered(s:ℝ):r (g s x)<r (g s w):=by
      change a/(d s (P s y)).2+(d s (P s y)).1<b/(d s (P s y)).2+(d s (P s y)).1
      linarith [div_lt_div_of_pos_right ab (pos s (P s y))]
    obtain ⟨t,h⟩:=ha
    let i:=z (P (-t) y)
    have struck:G t i.val=x.val:=(counter t y).trans (Prod.ext h rfl)
    have returns:G (-t) x.val=i.val:=by rw [←struck,←gbase,neg_add_cancel];exact za _
    have cut:r (g (-t) x)=0:=congrArg Prod.fst returns
    exact measured_whole_time_is_strictly_ordered_on_true_affine_fibres g r δ dp tct st x w ordered (-t) cut
  refine ⟨continuousOn_iff_continuous_restrict.mpr timeC,shift,metric,?_,⟨B,abs_nonneg _,bd⟩,?_⟩
  · exact WedgeEdge.original_one_sheet_actual_time_fills_every_affine_line sweep (fun x:Ω=>U x.val) sc timeC B (abs_nonneg _) bd
  · intro lo hi
    exact WedgeEdge.original_one_sheet_actual_closed_time_bands_compact sweep (fun x:Ω=>U x.val) sc timeC onto B lo hi bd
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_all_time_physical_affine_cocycle_with_compact_ordered_base_constructs_a_true_shared_strictly_increasing_stationary_time_and_compact_closed_bands
