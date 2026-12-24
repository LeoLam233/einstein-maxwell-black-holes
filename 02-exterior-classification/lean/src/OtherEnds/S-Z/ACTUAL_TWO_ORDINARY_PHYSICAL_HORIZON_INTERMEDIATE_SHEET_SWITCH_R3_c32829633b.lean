import TOD6_OTHER_END_ACTUAL_AT_EVERY_ACTUAL_ORDINARY_HORIZON_EVENT_THE_SAME_NATIVE_NULL_FOLIATION_ROOM_HAS_BOTH_PHYSICAL_CHART_INVERSES_AND_READS_ITS_OWN_TWO_ANGULAR_LABELS_ON_ALL_REAL_NULL_ARCS_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem OriginalActualOrdinaryNullLeafRoom.two_sufficiently_nearby_real_horizon_events_with_equal_angular_readings_are_the_actual_endpoints_of_one_and_the_same_nonstationary_native_null_generator_segment
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (A:OriginalActualOrdinaryNullLeafRoom H p):
    ∃O:Set M,IsOpen O ∧ p∈O ∧ O⊆A.domain ∧
      ∀x∈O,∀y∈O,x∈H.HplusClosed→y∈H.HplusClosed→(A.read x).2.1=(A.read y).2.1→
        let a:=(A.read x).1
        let b:=(A.read y).1
        let w:=(A.read x).2.1
        let c:=fun t:ℝ=>A.toPhysical (t,(w,0))
        c a=x ∧ c b=y ∧
          ∀t∈uIcc a b,c t∈A.domain ∧ c t∈H.HplusClosed ∧ (A.read (c t)).2.1=w ∧
            MDifferentiableAt RModel STModel c t ∧ velocity c t≠0 ∧ H.g (c t) (velocity c t) (velocity c t)=0:=by
  have source:∀ᶠ q in 𝓝 (0:OriginalGeneratorTubeParameters),A.toPhysical q∈A.domain:=A.to_regular.continuousAt.eventually (A.open_domain.mem_nhds (A.to_zero.symm ▸ A.center_mem))
  obtain ⟨r,hr,sub⟩:=Metric.nhds_basis_ball.mem_iff.mp (A.native_face.and source)
  have reads:∀ᶠ x in 𝓝 p,A.read x∈ball (0:OriginalGeneratorTubeParameters) r:=A.read_regular.continuousAt.eventually (A.read_center.symm ▸ ball_mem_nhds (0:OriginalGeneratorTubeParameters) hr)
  have all:∀ᶠ x in 𝓝 p,x∈A.domain ∧ A.toPhysical (A.read x)=x ∧ A.read x∈ball (0:OriginalGeneratorTubeParameters) r:=Filter.Eventually.and (show ∀ᶠ x in 𝓝 p,x∈A.domain from A.open_domain.mem_nhds A.center_mem) (A.event_inverse.and reads)
  obtain ⟨O,sm,op,mem⟩:=_root_.mem_nhds_iff.mp all
  refine ⟨O,op,mem,fun _ h=>(sm h).1,?_⟩
  intro x hx y hy xf yf same
  let a:=(A.read x).1
  let b:=(A.read y).1
  let w:=(A.read x).2.1
  let c:=fun t:ℝ=>A.toPhysical (t,(w,0))
  have room(q:M)(hq:q∈O): A.toPhysical (A.read q)=q ∧ A.read q∈ball (0:OriginalGeneratorTubeParameters) r:=(sm hq).2
  have radial(q:M)(hq:q∈O)(qf:q∈H.HplusClosed):(A.read q).2.2=0:=(sub (room q hq).2).1.2.1.mp ((room q hq).1.symm ▸ qf)
  have getX:A.read x=(a,(w,0)):=Prod.ext rfl (Prod.ext rfl (radial x hx xf))
  have getY:A.read y=(b,(w,0)):=Prod.ext rfl (Prod.ext same.symm (radial y hy yf))
  have bx:A.read x∈ball (0:OriginalGeneratorTubeParameters) r:=(room x hx).2
  have byy:A.read y∈ball (0:OriginalGeneratorTubeParameters) r:=(room y hy).2
  change max (dist a 0) (max (dist w 0) (dist (A.read x).2.2 0))<r at bx
  change max (dist b 0) (max (dist (A.read y).2.1 0) (dist (A.read y).2.2 0))<r at byy
  have ha:a∈Ioo (-r) r:=by simpa only [mem_Ioo,Real.dist_eq,sub_zero,abs_lt] using (max_lt_iff.mp bx).1
  have hb:b∈Ioo (-r) r:=by simpa only [mem_Ioo,Real.dist_eq,sub_zero,abs_lt] using (max_lt_iff.mp byy).1
  have hw:dist w 0<r:=(max_lt_iff.mp (max_lt_iff.mp bx).2).1
  refine ⟨(congrArg A.toPhysical getX).symm.trans (room x hx).1,(congrArg A.toPhysical getY).symm.trans (room y hy).1,?_⟩
  intro t ht
  have bt:t∈Ioo (-r) r:=⟨(lt_min ha.1 hb.1).trans_le ht.1,ht.2.trans_lt (max_lt ha.2 hb.2)⟩
  have n:(t,(w,0))∈ball (0:OriginalGeneratorTubeParameters) r:=by
    change max (dist t 0) (max (dist w 0) (dist (0:ℝ) 0))<r
    exact max_lt_iff.mpr ⟨by rwa [Real.dist_eq,sub_zero,abs_lt],max_lt_iff.mpr ⟨hw,by rwa [dist_self]⟩⟩
  obtain ⟨data,dom⟩:=sub n
  have ident:A.read (A.toPhysical ((t,(w,0)):OriginalGeneratorTubeParameters))=((t,(w,0)):OriginalGeneratorTubeParameters):=data.1
  have lab:(A.read (c t)).2.1=w:=by
    change (A.read (A.toPhysical (t,(w,0)))).2.1=w
    rw [ident]
  exact ⟨dom,data.2.1.mpr rfl,lab,data.2.2 rfl⟩
end
end EMClassification
#print axioms EMClassification.OriginalActualOrdinaryNullLeafRoom.two_sufficiently_nearby_real_horizon_events_with_equal_angular_readings_are_the_actual_endpoints_of_one_and_the_same_nonstationary_native_null_generator_segment
