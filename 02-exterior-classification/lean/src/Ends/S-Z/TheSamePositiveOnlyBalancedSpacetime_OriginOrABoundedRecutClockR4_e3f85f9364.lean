import C30RSeatEndsOneUniformSignedNormalInverseAndTheRealBalancedBoostGiveTheActualOpenZeroTimeReferenceAndTheExactPhysicalStationaryFibreR2
import C30RSeatEndsTheSameOriginalOrdinaryArmFermiWriterAndTheWholeBalancedReferenceAgreeAtEveryGenuineHeightInAnyFixedCompactLogarithmicStripOnASingleMarkedGermR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
local notation "Ω" => (ℝ×ℝ)

private theorem true_open_group_time_chart_of_positive_balanced_coordinates {C:Type*}[TopologicalSpace C]
 (P:StationaryFlow C)(pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2))(κ:ℝ)(kp:0<κ):
 ∃e:OpenPartialHomeomorph (ℝ×ℝ×C) (Ω×C),e.source={z|0<z.2.1} ∧
 e.target={z|0<z.1.1 ∧ 0<z.1.2} ∧ ∀z,e z=((z.2.1*Real.exp (κ*z.1),z.2.1*Real.exp (-(κ*z.1))),P.eval z.1 z.2.2):=by
 let S:Set (ℝ×ℝ×C):={z|0<z.2.1}
 let V:Set (Ω×C):={z|0<z.1.1 ∧ 0<z.1.2}
 let F:=fun z:ℝ×ℝ×C=>((z.2.1*Real.exp (κ*z.1),z.2.1*Real.exp (-(κ*z.1))),P.eval z.1 z.2.2)
 let r:=fun z:Ω×C=>Real.exp ((Real.log z.1.1+Real.log z.1.2)/2)
 let θ:=fun z:Ω×C=>(Real.log z.1.1-Real.log z.1.2)/(2*κ)
 let B:=fun z:Ω×C=>(θ z,r z,P.eval (-(θ z)) z.2)
 have fC:Continuous F:=by
   have et:Continuous (fun z:ℝ×ℝ×C=>κ*z.1):=continuous_const.mul continuous_fst
   exact ((continuous_snd.fst.mul (Real.continuous_exp.comp et)).prodMk (continuous_snd.fst.mul (Real.continuous_exp.comp et.neg))).prodMk (pc.comp (continuous_fst.prodMk continuous_snd.snd))
 have log0(z:ℝ×ℝ×C)(pos:0<z.2.1):(Real.log (F z).1.1=Real.log z.2.1+κ*z.1) ∧ (Real.log (F z).1.2=Real.log z.2.1-(κ*z.1)):=by
   dsimp only [F]
   rw [Real.log_mul pos.ne' (Real.exp_pos _).ne',Real.log_mul pos.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
   exact ⟨rfl,by ring⟩
 have left(z:ℝ×ℝ×C)(pos:z∈S):B (F z)=z:=by
   obtain ⟨fa,fb⟩:=log0 z pos
   have q:θ (F z)=z.1:=by dsimp only [θ];rw [fa,fb];field_simp [kp.ne'];ring
   have h:r (F z)=z.2.1:=by dsimp only [r];rw [fa,fb];convert Real.exp_log pos using 2 <;> ring
   change (θ (F z),r (F z),P.eval (-θ (F z)) (P.eval z.1 z.2.2))=z
   rw [q,h,←P.add,neg_add_cancel,P.zero]
 have right(z:Ω×C)(hz:z∈V):F (B z)=z:=by
   obtain ⟨a,b⟩:=hz
   have time:κ*θ z=(Real.log z.1.1-Real.log z.1.2)/2:=by dsimp only [θ];field_simp [kp.ne']
   have h₁:r z*Real.exp (κ*θ z)=z.1.1:=by
     dsimp only [r];rw [←Real.exp_add,time,show (Real.log z.1.1+Real.log z.1.2)/2+(Real.log z.1.1-Real.log z.1.2)/2=Real.log z.1.1 by ring,Real.exp_log a]
   have h₂:r z*Real.exp (-(κ*θ z))=z.1.2:=by
     dsimp only [r];rw [←Real.exp_add,time,show (Real.log z.1.1+Real.log z.1.2)/2+-((Real.log z.1.1-Real.log z.1.2)/2)=Real.log z.1.2 by ring,Real.exp_log b]
   change ((r z*Real.exp (κ*θ z),r z*Real.exp (-(κ*θ z))),P.eval (θ z) (P.eval (-(θ z)) z.2))=z
   rw [h₁,h₂,←P.add,add_neg_cancel,P.zero]
 let e:OpenPartialHomeomorph (ℝ×ℝ×C) (Ω×C):={
  toFun:=F, invFun:=B,source:=S,target:=V,
  map_source':=fun z pos=>⟨mul_pos pos (Real.exp_pos _),mul_pos pos (Real.exp_pos _)⟩
  map_target':=fun z _=>Real.exp_pos _
  left_inv':=left,right_inv':=right,
  open_source:=isOpen_lt continuous_const continuous_snd.fst
  open_target:=(isOpen_lt continuous_const continuous_fst.fst).inter (isOpen_lt continuous_const continuous_fst.snd)
  continuousOn_toFun:=fC.continuousOn
  continuousOn_invFun:=by
    intro z hz
    have ca:ContinuousAt (fun x:Ω×C=>Real.log x.1.1) z:=ContinuousAt.comp (f:=fun t:Ω×C=>t.1.1) (g:=Real.log) (Real.continuousAt_log hz.1.ne') continuousAt_fst.fst
    have cb:ContinuousAt (fun x:Ω×C=>Real.log x.1.2) z:=ContinuousAt.comp (f:=fun t:Ω×C=>t.1.2) (g:=Real.log) (Real.continuousAt_log hz.2.ne') continuousAt_fst.snd
    have qc:ContinuousAt θ z:=(ca.sub cb).div_const _
    have rc:ContinuousAt r z:=Real.continuous_exp.continuousAt.comp ((ca.add cb).div_const _)
    exact (qc.prodMk (rc.prodMk (pc.continuousAt.comp (qc.neg.prodMk continuousAt_snd)))).continuousWithinAt }
 exact ⟨e,rfl,rfl,fun _=>rfl⟩

/-- It is enough to have genuine spacetime inverses along the POSITIVE diagonal;
the actual stationary isometries produce the other time slices and hence the
zero-time quotient inverse. No negative radius, zero-radius physical point,
bound on the slice clock, or angular inverse for the recut is assumed. -/
theorem the_balanced_original_positive_material_writers_already_pay_the_native_local_inverse_of_their_actual_zero_time_quotient_reference
 {M S C:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]
 (H:ClassificationInput (M:=M) (S:=S))(P:StationaryFlow C)(pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2))
 (G:Ω×C→M)(κ d:ℝ)(kp:0<κ)(dp:0<d)
 (outside:∀r∈Ioo (0:ℝ) d,∀y,G ((r,r),y)∈H.outside)
 (fly:∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,H.flow.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,P.eval s y))
 (reg:∀r∈Ioo (0:ℝ) d,∀y,MaterialRoomAt G ((r,r),y)):
 let X:=↥(Ioo (0:ℝ) d)×C
 let i:=fun z:X=>(⟨G ((z.1.val,z.1.val),z.2),outside _ z.1.property z.2⟩:H.actualOutsideOpen)
 let b:=fun z:X=>H.actualOrbitProjection (i z)
 let J:=fun z:ℝ×X=>H.flow.eval z.1 (i z.2).val
 IsLocalHomeomorph b ∧ IsLocalHomeomorph J ∧ IsOpen (range J) ∧ range J⊆H.outside:=by
 classical
 intro X i b J
 obtain ⟨e,es,et,read⟩:=true_open_group_time_chart_of_positive_balanced_coordinates P pc κ kp
 let k:=fun z:ℝ×X=>(z.1,z.2.1.val,z.2.2)
 have ke:Topology.IsOpenEmbedding k:=Topology.IsOpenEmbedding.id.prodMap (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id)
 let Z:Set (ℝ×X):={z|z.1=0}
 have atz:IsLocalHomeomorphOn J Z:=by
   apply IsLocalHomeomorphOn.mk
   rintro ⟨s,x⟩ hs
   change s=0 at hs
   subst s
   let q:ℝ×X:=(0,x)
   letI :Nonempty (ℝ×X):=⟨q⟩
   let D:=ke.toOpenPartialHomeomorph k
   let F:=D.trans e
   have ds:q∈D.source:=trivial
   have inE:k q∈e.source:=by rw [es];exact x.1.property.1
   have qf:q∈F.source:=⟨ds,inE⟩
   have aq:F q=((x.1.val,x.1.val),x.2):=by change e (k q)=_;rw [read];simp [k,q,P.zero]
   obtain ⟨W,wp,gw⟩:=reg x.1.val x.1.property x.2
   have wf:F q∈W.source:=aq.symm ▸ wp
   let L:=F.trans W
   have lq:q∈L.source:=⟨qf,wf⟩
   have fc:ContinuousAt F q:=F.continuousAt qf
   have cmp:∀ᶠ z in 𝓝 q,G (F z)=L z:=fc.tendsto.eventually (aq.symm ▸ gw)
   have box:∀ᶠ z in 𝓝 q,(F z).1∈truePositiveNormalSquare d:=by
     have h:((F q).1)∈truePositiveNormalSquare d:=aq.symm ▸ ⟨x.1.property,x.1.property⟩
     exact fc.fst.preimage_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds h)
   have rep:∀ᶠ z in 𝓝 q,J z=L z:=by
     filter_upwards [cmp,box] with z gl positive
     have mv:=fly z.1 (z.2.1.val,z.2.1.val) ⟨z.2.1.property,z.2.1.property⟩
     have fr0:F z=((z.2.1.val*Real.exp (κ*z.1),z.2.1.val*Real.exp (-(κ*z.1))),P.eval z.1 z.2.2):=read _
     have fr:F z=(clockedOriginalNormalMove κ z.1 (z.2.1.val,z.2.1.val),P.eval z.1 z.2.2):=by simpa only [clockedOriginalNormalMove,mul_comm (z.2.1.val)] using fr0
     have aa:(F z).1=clockedOriginalNormalMove κ z.1 (z.2.1.val,z.2.1.val):=congrArg Prod.fst fr
     have st:=mv (aa ▸ positive) z.2.2
     exact st.trans ((congrArg G (show (clockedOriginalNormalMove κ z.1 (z.2.1.val,z.2.1.val),P.eval z.1 z.2.2)=F z from fr.symm)).trans gl)
   let W':=interior {z|J z=L z}
   have wq:q∈W':=mem_interior_iff_mem_nhds.mpr rep
   refine ⟨L.restrOpen W' isOpen_interior,⟨lq,wq⟩,?_⟩
   intro z hz
   exact (show z∈{z|J z=L z} from interior_subset hz.2)
 let P₀:StationaryFlow C:={eval:=fun _ x=>x,zero:=fun _=>rfl,add:=fun _ _ _=>rfl}
 have p₀c:Continuous (fun z:ℝ×C=>P₀.eval z.1 z.2):=continuous_snd
 obtain ⟨loc,op,_,inc,_,_,_,_⟩:=H.other_end_actual_the_balanced_physical_section_has_one_full_stationary_collar_and_its_true_quotient_graph_formula P₀ (fun _=>continuous_id) i atz
 obtain ⟨bl,_,_,_⟩:=H.other_end_actual_the_same_balanced_section_and_its_full_stationary_tube_have_the_same_actual_orbit_multiplicities_and_the_spatial_projection_is_locally_invertible P₀ p₀c i atz
 exact ⟨bl,loc,op,inc⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_balanced_original_positive_material_writers_already_pay_the_native_local_inverse_of_their_actual_zero_time_quotient_reference
