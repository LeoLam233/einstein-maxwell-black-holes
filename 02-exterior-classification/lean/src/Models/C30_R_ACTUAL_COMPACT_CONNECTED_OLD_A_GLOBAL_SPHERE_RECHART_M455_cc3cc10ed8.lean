import integration_tod3.RecoveryActualInnerUniformLimit
import Mathlib.Topology.Connected.Clopen

/-! A compact connected *original* angular label component is enough
for static development convergence. Uniform price on the entire
component is derived from local true old reference estimates; an
a priori global angular sphere chart or uniform global angular path
is not required. The real radial leg can be priced more strongly. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

theorem kn_actual_the_finitely_many_true_local_angular_costs_on_one_compact_connected_component_give_one_uniform_transverse_price_at_every_late_depth
    {Ω:Type*} [TopologicalSpace Ω] [CompactSpace Ω] [PreconnectedSpace Ω]
    (f:ℝ→Ω→SpaceModel) (s₀:ℝ) (a:Ω)
    (localPrice:∀w,∃U:Set Ω,IsOpen U ∧ w∈U ∧ ∃T≥s₀,∃C≥0,
      ∀s≥T,∀z∈U,‖f s z-f s w‖≤C*Real.exp (-(1/2:ℝ)*s)) :
    ∃T≥s₀,∃C≥0,∀s≥T,∀z,‖f s z-f s a‖≤C*Real.exp (-(1/2:ℝ)*s) := by
  classical
  let ρ:=fun s:ℝ=>Real.exp (-(1/2:ℝ)*s)
  let Z:Set Ω:={w | ∃T≥s₀,∃C≥0,∀s≥T,‖f s w-f s a‖≤C*ρ s}
  choose U op center T T0 B B0 bound using localPrice
  have wtrans(w z:Ω)(hz:z∈U w):w∈Z→z∈Z := by
    rintro ⟨t,t0,b,b0,h⟩
    refine ⟨max t (T w),t0.trans (le_max_left _ _),B w+b,add_nonneg (B0 w) b0,?_⟩
    intro s hs
    have p:=bound w s ((le_max_right _ _).trans hs) z hz
    have q:=h s ((le_max_left _ _).trans hs)
    change ‖f s z-f s w‖≤B w*ρ s at p
    calc
      _≤‖f s z-f s w‖+‖f s w-f s a‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
      _≤(B w+b)*ρ s:=(add_le_add p q).trans_eq (add_mul _ _ _).symm
  have ztrans(w z:Ω)(hz:z∈U w):z∈Z→w∈Z := by
    rintro ⟨t,t0,b,b0,h⟩
    refine ⟨max t (T w),t0.trans (le_max_left _ _),B w+b,add_nonneg (B0 w) b0,?_⟩
    intro s hs
    have p:=bound w s ((le_max_right _ _).trans hs) z hz
    have q:=h s ((le_max_left _ _).trans hs)
    change ‖f s z-f s w‖≤B w*ρ s at p
    rw [norm_sub_rev] at p
    calc
      _≤‖f s w-f s z‖+‖f s z-f s a‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
      _≤(B w+b)*ρ s:=(add_le_add p q).trans_eq (add_mul _ _ _).symm
  have zo:IsOpen Z:=isOpen_iff_mem_nhds.mpr fun w hw=>
    mem_of_superset ((op w).mem_nhds (center w)) (fun z hz=>wtrans w z hz hw)
  have zc:IsClosed Z:=isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun w hw=>
    mem_of_superset ((op w).mem_nhds (center w)) (fun z hz (bad:z∈Z)=>hw (ztrans w z hz bad)))
  have aZ:a∈Z:=⟨s₀,le_rfl,0,le_rfl,fun s _=>by simp⟩
  have every(w:Ω):w∈Z:=by
    rcases isClopen_iff.mp (show IsClopen Z from ⟨zc,zo⟩) with e|e
    · exact False.elim (notMem_empty a (e ▸ aZ))
    · exact e.symm ▸ mem_univ w
  choose R R0 A A0 price using every
  obtain ⟨I,cover⟩:=(isCompact_univ:IsCompact (univ:Set Ω)).elim_finite_subcover U op
    (fun y _=>mem_iUnion.mpr ⟨y,center y⟩)
  let t:=max s₀ 0+∑i∈I,max (max (T i) (R i)) 0
  let c:=∑i∈I,(B i+A i)
  have t0:s₀≤t:=(le_max_left _ _).trans <|
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>le_max_right _ _)
  have c0:0≤c:=Finset.sum_nonneg (fun i _=>add_nonneg (B0 i) (A0 i))
  refine ⟨t,t0,c,c0,?_⟩
  intro s hs y
  obtain ⟨i,hi⟩:=mem_iUnion.mp (cover (mem_univ y))
  obtain ⟨ii,iy⟩:=mem_iUnion.mp hi
  have g:max (max (T i) (R i)) 0≤t:=
    (Finset.single_le_sum (f:=fun i=>max (max (T i) (R i)) 0) (fun _ _=>le_max_right _ _) ii).trans
      (le_add_of_nonneg_left (le_max_right _ _))
  have ct:B i+A i≤c:=Finset.single_le_sum (fun j _=>add_nonneg (B0 j) (A0 j)) ii
  have bi:=bound i s ((le_max_left _ _).trans ((le_max_left _ _).trans (g.trans hs))) y iy
  have ai:=price i s ((le_max_right (T i) _).trans ((le_max_left _ _).trans (g.trans hs)))
  change ‖f s y-f s i‖≤B i*ρ s at bi
  change ‖f s y-f s a‖≤c*ρ s
  calc
    _≤‖f s y-f s i‖+‖f s i-f s a‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤(B i+A i)*ρ s:=(add_le_add bi ai).trans_eq (add_mul _ _ _).symm
    _≤_:=mul_le_mul_of_nonneg_right ct (Real.exp_pos _).le

theorem kn_actual_one_true_static_development_converges_uniformly_at_its_real_compact_label_from_its_radial_speed_and_the_same_old_local_angular_prices
    {Ω:Type*} [TopologicalSpace Ω] [CompactSpace Ω] [PreconnectedSpace Ω]
    (f:ℝ→Ω→SpaceModel) (s₀:ℝ) (a:Ω) (d:ℝ→SpaceModel)
    (C:ℝ) (C0:0≤C) (dc:ContinuousOn d (Ici s₀))
    (df:∀s≥s₀,HasDerivAt (fun s=>f s a) (d s) s)
    (radial:∀s≥s₀,‖d s‖≤C*Real.exp (-s))
    (localPrice:∀w,∃U:Set Ω,IsOpen U ∧ w∈U ∧ ∃T≥s₀,∃K≥0,
      ∀s≥T,∀z∈U,‖f s z-f s w‖≤K*Real.exp (-(1/2:ℝ)*s)) :
    ∃P:SpaceModel,∃T≥s₀,∃L≥0,(∀s≥T,∀z,‖f s z-P‖≤L*Real.exp (-(1/2:ℝ)*s)) ∧
      ∀W:Set SpaceModel,W∈𝓝 P→∃B≥T,∀s≥B,∀z,f s z∈W := by
  obtain ⟨R,R0,K,K0,trans⟩:=
    kn_actual_the_finitely_many_true_local_angular_costs_on_one_compact_connected_component_give_one_uniform_transverse_price_at_every_late_depth f s₀ a localPrice
  let T:=max R 0
  have early:s₀≤T:=R0.trans (le_max_left _ _)
  have dprice(s:ℝ)(hs:T≤s):‖d s‖≤C*Real.exp (-(1/2:ℝ)*s):=by
    have h:0≤s:=(le_max_right _ _).trans hs
    exact (radial s (early.trans hs)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) C0)
  have bridged(s:ℝ)(hs:T≤s):∀z,‖f s z-f s a‖≤K*Real.exp (-(1/2:ℝ)*s):=
    trans s ((le_max_left _ _).trans hs)
  obtain ⟨P,bound,lim⟩:=actual_recovery_same_inner_end_uniform_point (id:SpaceModel→SpaceModel) f a d T C K (1/2) C0 K0
    (by norm_num) (dc.mono (Ici_subset_Ici.2 early)) (fun s hs=>df s (early.trans hs)) dprice bridged
  exact ⟨P,T,early,K+C/(1/2),by positivity,bound,lim⟩
end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_finitely_many_true_local_angular_costs_on_one_compact_connected_component_give_one_uniform_transverse_price_at_every_late_depth
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_true_static_development_converges_uniformly_at_its_real_compact_label_from_its_radial_speed_and_the_same_old_local_angular_prices
