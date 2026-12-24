import C30RSeatEndsSmoothPhysicalTime
import C30RSeatEndsPhysicalGateJet
import C30RSeatEndsSmoothGate
open Set Filter Function Topology MeasureTheory
open scoped ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section

/-- Retain the original transition at every affine position, while using an
unbounded, continuous reading to track the physical exit on each side. -/
private theorem originalGateOwnWindowReading (h:ℝ→ℝ)(hc:Continuous h)(mon:Monotone h)(δ:ℝ)(dp:0<δ)
    (lo:∀x,x≤ -δ→h x=0)(hi:∀x,δ≤x→h x=1):
    ∃k:ℝ→ℝ,Continuous k ∧ (∀x,clipAtPhysicalRadius 1 (k x)=h x) ∧
    (∀x,x< -δ→k x< -1) ∧ ∀x,δ<x→1<k x:=by
  let k:=fun x:ℝ=>max 0 (x-δ)+(2*h x-1)-max 0 (-δ-x)
  have kc:Continuous k:=((continuous_const.max (continuous_id.sub continuous_const)).add ((continuous_const.mul hc).sub continuous_const)).sub
    (continuous_const.max (continuous_const.sub continuous_id))
  have down(x:ℝ)(l:x≤ -δ):k x = -1-(-δ-x):=by
    dsimp [k];rw [max_eq_left (by linarith : x-δ≤0),lo x l,max_eq_right (by linarith :0≤ -δ-x)];ring
  have up(x:ℝ)(u:δ≤x):k x=x-δ+1:=by
    dsimp [k];rw [max_eq_left (by linarith :-δ-x≤0),hi x u,max_eq_right (by linarith :0≤x-δ)];ring
  refine ⟨k,kc,?_,fun x l=>by rw [down _ l.le];linarith,fun x u=>by rw [up _ u.le];linarith⟩
  intro x
  by_cases left:x≤ -δ
  · rw [lo _ left];apply clip_zero_below 1 zero_lt_one;rw [down _ left];linarith
  by_cases right:δ≤x
  · rw [hi _ right];apply clip_one_above 1 zero_lt_one;rw [up _ right];linarith
  have bottom:0≤h x:=(lo (-δ) le_rfl) ▸ (mon (le_of_not_ge left))
  have top:h x≤1:=(hi δ le_rfl) ▸ (mon (le_of_not_ge right))
  have ke:k x=2*h x-1:=by dsimp [k];rw [max_eq_left (by linarith : x-δ≤0),max_eq_left (by linarith : -δ-x≤0)];ring
  unfold clipAtPhysicalRadius
  rw [ke,show ((2*h x-1)+(1:ℝ))/(2*1)=h x by ring,min_eq_right top,max_eq_right bottom]

/-- The smooth gate gives the *same* time-shifting construction from the
positive actual affine cocycle, with nonzero ordinary derivative at every
attained physical ray position. Neither monotonicity of instantaneous
stationary drift nor regularity of angle coordinates is an input. -/
theorem the_same_selected_gate_for_the_actual_translating_sheet_clock_retains_its_whole_nonconstant_time_window
    {C:Type*}[TopologicalSpace C][CompactSpace C][Nonempty C]
    (P:ℝ→C→C)(pc:Continuous (fun z:ℝ×C=>P z.1 z.2))(pz:∀y,P 0 y=y)(pg:∀s t y,P (s+t) y=P s (P t y))
    (d:ℝ→C→ℝ×ℝ)(dc:Continuous (fun z:ℝ×C=>d z.1 z.2))(pos:∀s y,0<(d s y).2)(zero:∀y,d 0 y=(0,1))
    (law:∀s t y,d (s+t) (P s y)=affinePairComposition (d s (P s y)) (d t y))
    (A:ℝ)(ap:0<A)(inc:∀s t:ℝ,A≤t-s→∀y,(d s y).1<(d t y).1):
    let G:=sweptAffineMovement P d;let Ω:=SweptAffineSet d
    ∃(h:ℝ→ℝ),ContDiff ℝ ∞ h ∧
      (∀w∈Ω,∃T:ℝ,0≤T ∧ ∀ᶠ z:ℝ×C in 𝓝 w,∀s∉Icc (-T) T,h ((G s z).1)=clipAtPhysicalRadius 1 s) ∧
      let U:=regularPhysicalSheetTime P d h
      ContinuousOn U Ω ∧ (∀s w,w∈Ω→U (G s w)=U w+s) ∧
      (∀y r,(r,y)∈Ω→∃u>0,HasDerivAt (fun b:ℝ=>U (b,y)) u r) ∧
      (∀y,Surjective (fun t:ℝ=>U ((d t y).1,y))) ∧
      ∀lo hi:ℝ,IsCompact ((fun x:Ω=>U x.val) ⁻¹' Icc lo hi):=by
  intro G Ω
  obtain ⟨maps,za,ga,ca,_⟩:=measured_all_time_affine_cocycle_acts_continuously_on_the_entire_swept_stationary_sheet P pc pz pg d dc pos zero law
  obtain ⟨δ,dp,_,exit⟩:=actual_swept_affine_sheet_has_a_single_cutoff_strip_and_locally_uniform_stationary_entry_and_exit_times P d dc pos zero law A ap inc
  obtain ⟨c,_,gate⟩:=one_smooth_stationary_sheet_cutoff_has_an_exact_positive_affine_derivative_on_the_original_zero_section
  let h:=physicalSmoothSheetGate c δ
  obtain ⟨hs,mon,lo,hi,_,hc,_,hz⟩:=gate δ dp
  obtain ⟨k,kc,value,lower,upper⟩:=originalGateOwnWindowReading h hs.continuous mon δ dp lo hi
  refine ⟨h,hs,?_,?_⟩
  · intro w hit
    obtain ⟨T,tp,ends⟩:=exit w hit
    let B:=max T 1
    have tb:T≤B:=le_max_left _ _
    have ob:1≤B:=le_max_right _ _
    refine ⟨B,le_trans zero_le_one ob,?_⟩
    filter_upwards [ends] with z hz s out
    by_cases right:B≤s
    · exact (hi _ (hz.1 s (tb.trans right)).le).trans (clip_one_above 1 zero_lt_one (ob.trans right)).symm
    · have left:s< -B:=by by_contra! left;exact out ⟨left,(le_of_not_ge right)⟩
      exact (lo _ (hz.2 s (left.le.trans (neg_le_neg tb))).le).trans (clip_zero_below 1 zero_lt_one (left.le.trans (neg_le_neg ob))).symm
  intro U
  let g:=fun (s:ℝ)(x:Ω)=>(⟨G s x.val,maps s x.property⟩:Ω)
  let r:=fun x:Ω=>k x.val.1
  have eq(x:Ω):measuredWholeTime g r 1 x=U x.val:=by
    unfold measuredWholeTime
    change (∫s:ℝ,clipAtPhysicalRadius 1 (k _) - _)=(∫s:ℝ,h _- _)
    simp_rw [value]
    rfl
  have rough:Continuous (fun z:ℝ×Ω=>r (g z.1 z.2)):=kc.comp
    (continuous_fst.comp (ca.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))
  have gt(s t:ℝ)(x:Ω):g (s+t) x=g s (g t x):=Subtype.ext (ga s t x.val)
  have strip(x:Ω):∃T:ℝ,0≤T ∧ ∀ᶠ v:Ω in 𝓝 x,(∀s,T≤s→1<r (g s v)) ∧ ∀s,s≤ -T→ r (g s v)< -1:=by
    obtain ⟨T,tp,hits⟩:=exit x.val x.property
    refine ⟨T,tp,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually hits] with w hw
    exact ⟨fun s ss=>upper _ (hw.1 s ss),fun s ss=>lower _ (hw.2 s ss)⟩
  have timeC:Continuous (fun x:Ω=>U x.val):=by
    rw [←show measuredWholeTime g r 1=(fun x:Ω=>U x.val) from funext eq]
    exact the_measured_whole_time_is_continuous_from_its_actual_locally_uniform_stationary_exit_strips g r 1 zero_lt_one rough strip
  have shift(s:ℝ)(w:ℝ×C)(hw:w∈Ω):U (G s w)=U w+s:=by
    have h':=measured_two_sided_stationary_strip_pays_its_own_whole_time_with_exact_translation g r 1 zero_lt_one gt
      (fun x=>rough.comp (continuous_id.prodMk continuous_const)) (fun x=>by obtain ⟨T,tp,b⟩:=strip x;exact ⟨T,tp,b.self_of_nhds⟩) s ⟨w,hw⟩
    simpa only [eq] using h'
  let z:C→Ω:=fun y=>⟨(0,y),0,congrArg Prod.fst (zero y)⟩
  let sweep:ℝ×C→Ω:=fun w=>⟨((d w.1 w.2).1,w.2),w.1,rfl⟩
  have zc:Continuous z:=(continuous_const.prodMk continuous_id).subtype_mk _
  have sc:Continuous sweep:=(dc.fst.prodMk continuous_snd).subtype_mk _
  have onto:Surjective sweep:=by intro p;obtain ⟨t,hit⟩:=p.property;exact ⟨(t,p.val.2),Subtype.ext (Prod.ext hit rfl)⟩
  have counter(s:ℝ)(y:C):G s (z (P (-s) y)).val=(sweep (s,y)).val:=by
    change (readLift (d s (P s (P (-s) y))) 0,P s (P (-s) y))=_
    rw [←pg,add_neg_cancel,pz];simp [readLift,sweep]
  have gbase(s t:ℝ)(w:ℝ×C):G (s+t) w=G s (G t w):=ga s t w
  obtain ⟨Y,_,bound⟩:=isCompact_univ.exists_isMaxOn (s:=univ) univ_nonempty (timeC.comp zc).abs.continuousOn
  let B:=|U (z Y).val|
  have bd(s:ℝ)(y:C):|U (sweep (s,y)).val-s|≤B:=by
    rw [←counter,shift s (z (P (-s) y)).val (z _).property,add_sub_cancel_right]
    exact bound (mem_univ _)
  refine ⟨continuousOn_iff_continuous_restrict.mpr timeC,shift,?_,
    WedgeEdge.original_one_sheet_actual_time_fills_every_affine_line sweep (fun x:Ω=>U x.val) sc timeC B (abs_nonneg _) bd,
    fun l u=>WedgeEdge.original_one_sheet_actual_closed_time_bands_compact sweep (fun x:Ω=>U x.val) sc timeC onto B l u bd⟩
  intro y b hit
  obtain ⟨t,reach⟩:=hit
  let α:=fun s:ℝ=>(d s (P s y)).2⁻¹
  let β:=fun s:ℝ=>(d s (P s y)).1
  have entries:Continuous (fun s:ℝ=>d s (P s y)):=dc.comp (continuous_id.prodMk (pc.comp (continuous_id.prodMk continuous_const)))
  have ac:Continuous α:=entries.snd.inv₀ (fun s=>(pos _ _).ne')
  have bc:Continuous β:=entries.fst
  have read(s x:ℝ):(G s (x,y)).1=α s*x+β s:=by change x/(d s (P s y)).2+_= _;rw [div_eq_inv_mul]
  have cut:G (-t) (b,y)=(z (P (-t) y)).val:=by
    have through:G t (z (P (-t) y)).val=(b,y):=(counter t y).trans (Prod.ext reach rfl)
    rw [←through,←gbase,neg_add_cancel];exact za _
  have crossed:α (-t)*b+β (-t)=0:=(read (-t) b).symm.trans (congrArg Prod.fst cut)
  obtain ⟨T,tp,hits⟩:=exit (b,y) ⟨t,reach⟩
  let B':=max T 1
  have strip':∀ᶠ x:ℝ in 𝓝 b,(∀s,B'≤s→δ<α s*x+β s) ∧ ∀s,s≤ -B'→α s*x+β s< -δ:=by
    filter_upwards [((continuous_id.prodMk (continuous_const (y:=y))).continuousAt (x:=b)).tendsto.eventually hits] with x hx
    exact ⟨fun s ss=>(read s x) ▸ hx.1 s ((le_max_left _ _).trans ss),
      fun s ss=>(read s x) ▸ hx.2 s (ss.trans (neg_le_neg (le_max_left _ _)))⟩
  have q:=the_true_regularized_sheet_time_has_its_positive_derivative_on_the_whole_attained_affine_fibre h α β hs mon hc hz ac bc
    (fun s=>inv_pos.mpr (pos _ _)) δ lo hi b (-t) crossed B' (le_max_right _ _) strip'
  have same:(fun x:ℝ=>U (x,y))=smoothRenormalizedFibreTime h α β:=by
    funext x;change (∫s:ℝ,h ((G s (x,y)).1)-_)=(∫s:ℝ,h (α s*x+β s)-_);simp_rw [read]
  exact ⟨_,q.2.1,same ▸ q.2.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_selected_gate_for_the_actual_translating_sheet_clock_retains_its_whole_nonconstant_time_window
