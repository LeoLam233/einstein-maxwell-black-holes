import C30RSeatEndsTheActualBareExteriorHasOneCountedEndRosterWhoseOrdinaryBranchesUseTheirGenuineNormalizedClocksAndTheirOwnPhysicalMetricAndFieldOnExactlyTheSameDisjointLogarithmicProducts
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


/-- The invariant radius is defined by the counted quotient chart, not by
extending an unrelated local function on the horizon.  All time translates
of a deep original point have the same value.  Conversely each point of
that very saturated open end lies on the chosen physical writer J. -/
theorem the_counted_logarithmic_inverse_and_its_own_zero_time_material_writer_supply_an_invariant_true_spacetime_radius_on_the_whole_saturated_deep_product
 {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
 (t:ℝ)(tp:0<t)(ta:t<D.a)
 (target:e.target=Ioi (-Real.log t)×ˢ(univ:Set ↥c.val))
 (closed:∀a,-Real.log t<a→IsClosed {q|q∈e.source ∧ a≤(e q).1})
 (read:∀a,-Real.log t<a→∀y:↥c.val,∃v:↥(Ioo (0:ℝ) D.a),
   v.val=Real.exp (-a) ∧ e.symm (a,y)=D.b (v,y))
 (J:ℝ→ℝ×↥c.val→M)
 (base:∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,∃h:J v.1.val (0,v.2)∈H.outside,
   D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),h⟩)
 (up:Bool)(ε:ℝ)(ep:0<ε)
 (flow:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×↥c.val,∀s,
   J r (w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w))
 (x:H.FarLabel)(away:H.actualTailQuotient x∉e.source):
 ∃w>0,∃ρ:M→ℝ,∃A:ℝ→Set M,
  (∀r∈Ioo (0:ℝ) w,∀s:ℝ,∀y:↥c.val,ρ (J r (s,y))=r) ∧
  ∀v∈Ioo (0:ℝ) w,IsOpen (A v) ∧ A v⊆H.outside ∧
     (∀a∈Ioo (0:ℝ) v,IsOpen (H.outside \ (A v∩{z|ρ z≤a}))) ∧
     (∀s,H.flow.eval s (H.selectedEnd.ι x.val)∉A v) ∧
     (∀r∈Ioo (0:ℝ) v,∀s:ℝ,∀y:↥c.val,J r (s,y)∈A v) ∧
     ∀z∈A v,∃r∈Ioo (0:ℝ) v,∃s:ℝ,∃y:↥c.val,J r (s,y)=z:=by
 classical
 let Q:=OrbitSpace H.flow H.outside
 let π:H.outside→Q:=H.actualOrbitProjection
 let depth:=fun q:Q=>(e q).1
 let lr:=fun q:Q=>Real.exp (-depth q)
 let ρ:=fun z:M=>if h:z∈H.outside then lr (π ⟨z,h⟩) else 0
 let A:=fun v:ℝ=>(Subtype.val:H.outside→M) '' (π ⁻¹' {q|q∈e.source ∧ lr q<v})
 let w:=min t ε
 have wp:0<w:=lt_min tp ep
 have reuse(p:H.outside):ρ p.val=lr (π p):=dif_pos p.property
 have mem (p:H.outside)(v:ℝ):p.val∈A v ↔ π p∈e.source ∧ lr (π p)<v:=by
   constructor
   · rintro ⟨p',hp,eq⟩
     have h:p'=p:=Subtype.ext eq
     exact h ▸ hp
   · intro hp;exact ⟨p,hp,rfl⟩
 have openD:IsOpenMap (Subtype.val:H.outside→M):=(show IsOpen H.outside from H.actualOutsideOpen.isOpen).isOpenMap_subtype_val
 have pic:Continuous π:=H.actualOutsideOrbitOpenProjection.continuous
 have lrC:ContinuousOn lr e.source:=Real.continuous_exp.comp_continuousOn (continuous_fst.comp_continuousOn e.continuousOn).neg
 have sq(v:ℝ):IsOpen {q|q∈e.source ∧ lr q<v}:=by
   exact lrC.isOpen_inter_preimage e.open_source isOpen_Iio
 have outside(v:ℝ):A v⊆H.outside:=by rintro z ⟨p,h,rfl⟩;exact p.property
 have proper(p q:H.outside)(s:ℝ)(h:H.flow.eval s p.val=q.val):π p=π q:=
   Quotient.sound (show (orbitSetoid H.flow H.outside).r p q from ⟨s,h⟩)
 have logLt {r:ℝ}(rp:0<r)(rt:r<t):-Real.log t < -Real.log r:=neg_lt_neg ((Real.log_lt_log_iff rp tp).mpr rt)
 have back(r:ℝ)(rr:r∈Ioo (0:ℝ) w)(s:ℝ)(y:↥c.val):
    ∃p:H.outside,p.val=J r (s,y) ∧ π p∈e.source ∧ lr (π p)=r:=by
   let y':=D.P.eval (-s) y
   have undo:D.P.eval s y'=y:=by dsimp [y'];rw [←D.P.add,add_neg_cancel,D.P.zero]
   have shift:H.flow.eval (orientedStationaryTime up s) (J r (0,y'))=J r (s,y):=by
     simpa only [zero_add,undo] using (flow r ⟨rr.1,rr.2.trans_le (min_le_right _ _)⟩ (0,y') s).symm
   have rt:=rr.2.trans_le (min_le_left t ε)
   let v:↥(Ioo (0:ℝ) D.a):=⟨r,rr.1,rt.trans ta⟩
   obtain ⟨h,rb⟩:=base (v,y')
   let p₀:H.outside:=⟨J r (0,y'),h⟩
   let p:H.outside:=⟨J r (s,y),shift ▸ H.outside_stationary (orientedStationaryTime up s) h⟩
   have same:π p= D.b (v,y') := (proper p₀ p _ shift).symm.trans rb.symm
   have lp:=logLt rr.1 rt
   let q:=(-Real.log r,y')
   have qt:q∈e.target:=by rw [target];exact ⟨lp,mem_univ _⟩
   obtain ⟨v',val,br⟩:=read (-Real.log r) lp y'
   have vq:v'=v:=Subtype.ext (by simpa only [neg_neg,Real.exp_log rr.1] using val)
   have hit:π p=e.symm q:=same.trans (by simpa only [vq] using br.symm)
   refine ⟨p,rfl,hit ▸ e.map_target qt,?_⟩
   change Real.exp (-(e (π p)).1)=r
   rw [hit,e.right_inv qt]
   exact (congrArg Real.exp (neg_neg _)).trans (Real.exp_log rr.1)
 refine ⟨w,wp,ρ,A,?_,?_⟩
 · intro r rr s y
   obtain ⟨p,pv,ps,hr⟩:=back r rr s y
   exact pv ▸ (reuse p).trans hr
 · intro v hv
   refine ⟨openD _ ((sq v).preimage pic),outside v,?_,?_,?_,?_⟩
   · intro a ha
     have bound:=closed (-Real.log a) (logLt ha.1 (ha.2.trans (hv.2.trans_le (min_le_left _ _))))
     let C:Set Q:={q|q∈e.source ∧ -Real.log a≤(e q).1}
     have iffC(q:Q):lr q≤a ↔ -Real.log a≤(e q).1:=by
       change Real.exp (- (e q).1)≤a ↔ _
       rw [←Real.exp_log ha.1,Real.exp_le_exp,Real.log_exp,neg_le]
     have eq:H.outside \ (A v∩{z|ρ z≤a}) = (Subtype.val:H.outside→M) '' (π ⁻¹' Cᶜ):=by
       ext z;constructor
       · rintro ⟨hz,no⟩
         let p:H.outside:=⟨z,hz⟩
         refine ⟨p,?_,rfl⟩
         intro bad
         have rlow:lr (π p)≤a:=(iffC _).mpr bad.2
         exact no ⟨(mem p v).mpr ⟨bad.1,rlow.trans_lt ha.2⟩,(reuse p).trans_le rlow⟩
       · rintro ⟨p,cp,rfl⟩
         refine ⟨p.property,?_⟩;rintro ⟨inA,low⟩
         exact cp ⟨((mem p v).mp inA).1,(iffC _).mp ((reuse p).symm.trans_le low)⟩
     rw [eq]
     exact openD _ (bound.isOpen_compl.preimage pic)
   · intro s h
     let p:H.outside:=⟨H.flow.eval s (H.selectedEnd.ι x.val),outside v h⟩
     have orig:H.flow.eval s (H.actualTailCut x).val.val=p.val:=by rw [H.actualTailCut_val]
     apply away
     change π (H.actualTailCut x).val∈e.source
     rw [proper (H.actualTailCut x).val p s orig]
     exact ((mem p v).mp h).1
   · intro r hr s y
     obtain ⟨p,pq,ps,lo⟩:=back r ⟨hr.1,hr.2.trans hv.2⟩ s y
     exact pq ▸ (mem p v).mpr ⟨ps,lo.trans_lt hr.2⟩
   · intro z hz
     let p:H.outside:=⟨z,outside v hz⟩
     obtain ⟨qs,small⟩:=(mem p v).mp hz
     let q:=π p;let a:=(e q).1;let y:=(e q).2
     have ht: a > -Real.log t:=by have h:=e.map_source qs;rw [target] at h;exact h.1
     obtain ⟨u,ur,br⟩:=read a ht y
     let r:=lr q
     have rp:0<r:=Real.exp_pos _
     have ur':u.val=r:=ur
     obtain ⟨h,rb⟩:=base (u,y)
     let p₀:H.outside:=⟨J r (0,y),ur' ▸ h⟩
     have bval:D.b (u,y)=π p₀:=by
       change D.b (u,y)=π ⟨J u.val (0,y),h⟩ at rb
       exact rb.trans (congrArg π (Subtype.ext (congrArg (fun v:ℝ=>J v (0,y)) ur')))
     have orbit:π p₀=π p:=bval.symm.trans (br.symm.trans (e.left_inv qs))
     obtain ⟨s,eq⟩:=(show (orbitSetoid H.flow H.outside).r p₀ p from Quotient.exact orbit)
     let s':=orientedStationaryTime up s
     have rev:orientedStationaryTime up s'=s:=by cases up <;> simp [s',orientedStationaryTime]
     have re:r<ε:=small.trans (hv.2.trans_le (min_le_right _ _))
     refine ⟨r,⟨rp,small⟩,s',D.P.eval s' y,?_⟩
     simpa only [zero_add,rev] using (flow r ⟨rp,re⟩ (0,y) s').trans (by simpa only [rev] using eq)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_counted_logarithmic_inverse_and_its_own_zero_time_material_writer_supply_an_invariant_true_spacetime_radius_on_the_whole_saturated_deep_product
