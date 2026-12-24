import C30RSeatEndsJointAffine
open Set Filter Function Topology
namespace EMClassification.C30RSeatEnds
noncomputable section

/-- The range of the actual ordered time readings over each angle is an OPEN
interval, even though a time graph need not be monotone. The union of these
intervals is open jointly in affine position and angle. -/
theorem jointly_continuous_strictly_advancing_time_graphs_give_an_actual_open_interval_sheet
    {C:Type*}[TopologicalSpace C](f:ℝ→C→ℝ)(ct:Continuous (fun z:ℝ×C=>f z.1 z.2))
    (up:Bool)(A:ℝ)(ap:0<A)(inc:∀s t:ℝ,A≤(if up then t-s else s-t)→∀y,f s y<f t y):
    let I:=fun y:C=>range (fun s:ℝ=>f s y)
    let Ω:Set (ℝ×C):={z|z.1∈I z.2}
    IsOpen Ω ∧ ∀y,IsOpen (I y) ∧ OrdConnected (I y) ∧
      ∀r:ℝ,r∈I y↔∃a b:ℝ,f a y<r ∧ r<f b y:=by
  intro I Ω
  have seg(y:C):OrdConnected (I y):= (isPreconnected_range (ct.comp (continuous_id.prodMk continuous_const))).ordConnected
  have joined(y:C)(r:ℝ):r∈I y ↔ ∃a b:ℝ,f a y<r ∧ r<f b y:=by
    constructor
    · rintro ⟨s,rfl⟩
      cases up
      · exact ⟨s+A,s-A,inc (s+A) s (by simp) y,inc s (s-A) (by simp) y⟩
      · exact ⟨s-A,s+A,inc (s-A) s (by simp) y,inc s (s+A) (by simp) y⟩
    · rintro ⟨s,t,left,right⟩
      exact (seg y).out (show f s y∈I y from mem_range_self s) (show f t y∈I y from mem_range_self t) ⟨left.le,right.le⟩
  have fixed(s:ℝ):Continuous (fun z:ℝ×C=>f s z.2):=ct.comp (continuous_const.prodMk continuous_snd)
  have openSheet:IsOpen Ω:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨r,y⟩ h
    obtain ⟨s,t,left,right⟩:=(joined y r).mp h
    have lt:IsOpen {w:ℝ×C|f s w.2<w.1}:=isOpen_lt (fixed s) continuous_fst
    have gt:IsOpen {w:ℝ×C|w.1<f t w.2}:=isOpen_lt continuous_fst (fixed t)
    filter_upwards [lt.mem_nhds left,gt.mem_nhds right] with z l h
    exact (joined _ _).mpr ⟨s,t,l,h⟩
  exact ⟨openSheet,fun y=>⟨openSheet.preimage (continuous_id.prodMk continuous_const),seg y,joined y⟩⟩

/-- On the actually swept open sheet, the measured positive affine transport
is defined for *every* stationary time, not just at period or near zero. -/
theorem measured_all_time_affine_cocycle_acts_continuously_on_the_entire_swept_stationary_sheet
    {C:Type*}[TopologicalSpace C](P:ℝ→C→C)(pc:Continuous (fun a:ℝ×C=>P a.1 a.2))(zp:∀y,P 0 y=y)(gp:∀s t y,P (s+t) y=P s (P t y))
    (d:ℝ→C→ℝ×ℝ)(dc:Continuous (fun a:ℝ×C=>d a.1 a.2))(pos:∀s y,0<(d s y).2)
    (zd:∀y,d 0 y=(0,1))(law:∀s t y,d (s+t) (P s y)=affinePairComposition (d s (P s y)) (d t y)):
    let I:=fun y:C=>range (fun t:ℝ=>(d t y).1)
    let Ω:Set (ℝ×C):={p|p.1∈I p.2}
    let act:=fun (s:ℝ)(v:ℝ×C)=>(readLift (d s (P s v.2)) v.1,P s v.2)
    (∀s,MapsTo (act s) Ω Ω) ∧ (∀v,act 0 v=v) ∧ (∀s t v,act (s+t) v=act s (act t v)) ∧
      Continuous (fun z:ℝ×(ℝ×C)=>act z.1 z.2) ∧ ∀s y,BijOn (readLift (d s (P s y))) (I y) (I (P s y)):=by
  intro I Ω act
  have graph(s t:ℝ)(y:C):readLift (d s (P s y)) (d t y).1=(d (s+t) (P s y)).1:=(congrArg Prod.fst (law s t y)).symm
  have onto(s:ℝ)(y:C):SurjOn (readLift (d s (P s y))) (I y) (I (P s y)):=by
    rintro _ ⟨t,rfl⟩
    refine ⟨(d (t-s) y).1,mem_range_self _,?_⟩
    rw [graph];congr 2;ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro s v
    rintro ⟨t,eq⟩
    refine ⟨s+t,?_⟩
    exact (graph s t v.2).symm.trans (congrArg (readLift _) eq)
  · rintro ⟨r,y⟩
    change (readLift (d 0 (P 0 y)) r,P 0 y)=(r,y)
    simp [zp,zd,readLift]
  · rintro s t ⟨r,y⟩
    have ls:=law s t (P t y)
    apply Prod.ext
    · change readLift (d (s+t) (P (s+t) y)) r=readLift (d s (P s (P t y))) (readLift (d t (P t y)) r)
      rw [gp,ls]
      simp only [affinePairComposition,readLift]
      field_simp [(pos s (P s (P t y))).ne',(pos t (P t y)).ne'];ring
    · exact gp s t y
  · have cp:Continuous (fun z:ℝ×(ℝ×C)=>P z.1 z.2.2):=pc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have cd:Continuous (fun z:ℝ×(ℝ×C)=>d z.1 (P z.1 z.2.2)):=dc.comp (continuous_fst.prodMk cp)
    exact (((continuous_fst.comp continuous_snd).div cd.snd (fun z=>(pos _ _).ne')).add cd.fst).prodMk cp
  · intro s y
    refine ⟨?_,(show StrictMono (readLift (d s (P s y))) from fun a b h=>by
      change a/(d s (P s y)).2+(d s (P s y)).1<b/(d s (P s y)).2+(d s (P s y)).1
      linarith [div_lt_div_of_pos_right h (pos s (P s y))]).injective.injOn,onto s y⟩
    rintro _ ⟨t,rfl⟩
    exact ⟨s+t,(graph s t y).symm⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.jointly_continuous_strictly_advancing_time_graphs_give_an_actual_open_interval_sheet
#print axioms EMClassification.C30RSeatEnds.measured_all_time_affine_cocycle_acts_continuously_on_the_entire_swept_stationary_sheet
