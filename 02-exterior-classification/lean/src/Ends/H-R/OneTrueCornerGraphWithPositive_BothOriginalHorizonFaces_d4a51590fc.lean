import C30RSeatEndsBothPositiveNormalCoordinatesOnTheActualCutExtendJointlyToTheirCorrectClosedAxisAtProductZeroEvenWhereTheBoundaryChangesFaceR2
open Filter Function Set Metric Topology
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option maxHeartbeats 0

/-- In contrast with a positive-root lemma this selects the TWO actual
nonnegative normal readings jointly through the changing ordinary lip;
it keeps the whole original physical graph in the requested neighbourhood. -/
theorem an_actual_oppositely_crossed_smooth_corner_section_pays_a_uniform_closed_product_interval_and_its_true_complementary_normal_readings_in_one_physical_room
    {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y](b:ℝ×Y→ℝ)(o:Y)
    (zero:b (0,o)=0)(reg:∀ᶠ z in 𝓝 ((0:ℝ),o),DifferentiableAt ℝ b z ∧ 0<fderiv ℝ b z (1,0))
    (W:Set ((ℝ×Y)×ℝ))(near:W∈𝓝 ((0,o),0)):
    ∃a>0,∃δ>0,∃V:Set Y,IsOpen V ∧ o∈V ∧
      ∃u v:↥(Ico (0:ℝ) δ)×↥V→ℝ,Continuous u ∧ Continuous v ∧
        ∀z,let y:=z.2.val;let s:=z.1.val
          u z∈Ico 0 a ∧ 0≤v z ∧ v z=b (u z,y) ∧ u z*v z=s ∧ ((u z,y),v z)∈W ∧
          (0<s→0<u z ∧ 0<v z) ∧
          (s=0→((u z=0 ∧ v z=b (0,y)) ∨ (v z=0 ∧ b (u z,y)=0))) ∧
          ∀t∈Icc (0:ℝ) a,0≤b (t,y)→t*b (t,y)=s→t=u z:=by
  classical
  let G:=fun z:ℝ×Y=>(z,b z)
  have gz:G (0,o)=((0,o),0):=Prod.ext rfl zero
  have n:Tendsto G (𝓝 (0,o)) (𝓝 ((0,o),0)):=gz ▸ (continuousAt_id.prodMk reg.self_of_nhds.1.continuousAt).tendsto
  obtain ⟨R,Rp,room⟩:=Metric.mem_nhds_iff.mp (reg.and (n.eventually near))
  let a:=R/2
  have ap:0<a:=half_pos Rp
  have ar:a<R:=half_lt_self Rp
  have get(t:ℝ)(ht:t∈Icc (0:ℝ) a)(y:Y)(hy:dist y o<a):DifferentiableAt ℝ b (t,y) ∧
      0<fderiv ℝ b (t,y) (1,0) ∧ ((t,y),b (t,y))∈W:=by
    have inB:(t,y)∈Metric.ball ((0:ℝ),o) R:=by
      change max (dist t 0) (dist y o)<R
      exact max_lt_iff.mpr ⟨by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1];exact ht.2.trans_lt ar,hy.trans ar⟩
    have props:=room inB
    exact ⟨props.1.1,props.1.2,props.2⟩
  have mono(y:Y)(hy:dist y o<a):StrictMonoOn (fun t:ℝ=>b (t,y)) (Icc 0 a):=by
    have d(t:ℝ)(ht:t∈Icc (0:ℝ) a):HasDerivAt (fun s:ℝ=>b (s,y)) (fderiv ℝ b (t,y) (1,0)) t:=
      (get t ht y hy).1.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht=>(d t ht).continuousAt.continuousWithinAt
    · intro t ht
      have v:t∈Icc (0:ℝ) a:=interior_subset ht
      rw [(d t v).deriv];exact (get t v y hy).2.1
  have oa:dist o o<a:=by simpa using ap
  have ht:0<b (a,o):=zero ▸ mono o oa (left_mem_Icc.mpr ap.le) (right_mem_Icc.mpr ap.le) ap
  let δ:=a*b (a,o)/2
  have dp:0<δ:=half_pos (mul_pos ap ht)
  have hi:δ<a*b (a,o):=half_lt_self (mul_pos ap ht)
  have edge:ContinuousAt (fun y:Y=>a*b (a,y)) o:=continuousAt_const.mul
    ((get a (right_mem_Icc.mpr ap.le) o oa).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
  obtain ⟨V,sub,vo,ov⟩:=_root_.mem_nhds_iff.mp (inter_mem (ball_mem_nhds o ap) (edge.eventually (Ioi_mem_nhds hi)))
  have v(y:Y)(hy:y∈V):dist y o<a ∧ δ<a*b (a,y):=sub hy
  obtain ⟨u,w,uc,wc,result⟩:=the_positive_section_equation_has_one_continuous_pair_on_its_closed_normal_product_including_the_actual_axis_switch b V a δ ap dp
    (fun z hz=>(get z.1 hz.1 z.2 (v z.2 hz.2).1).1.continuousAt.continuousWithinAt)
    (fun y hy=>mono y (v y hy).1) (fun y hy=>(v y hy).2)
  refine ⟨a,ap,δ,dp,V,vo,ov,u,w,uc,wc,?_⟩
  intro z
  obtain ⟨ua,wp,eq,prod,pos,lim,only⟩:=result z
  exact ⟨ua,wp,eq,prod,eq.symm ▸ (get (u z) ⟨ua.1,ua.2.le⟩ z.2.val (v _ z.2.property).1).2.2,pos,lim,only⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_actual_oppositely_crossed_smooth_corner_section_pays_a_uniform_closed_product_interval_and_its_true_complementary_normal_readings_in_one_physical_room
