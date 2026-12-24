import TOD4_TOD5_S1_ACTUAL_LOCAL_SMOOTH_INWARD_VECTOR_HAS_ITS_OWN_TRUE_FLOW_BOX
import TOD6_OTHER_END_ACTUAL_C30R_TRUE_SMOOTH_NONAFFINITY_GERM_ON_THE_NATIVE_THREE_COORDINATE_HORIZON_HAS_A_GLOBALLY_SMOOTH_COEFFICIENT_WITH_IDENTICAL_VALUES_ON_ONE_CENTERED_NEIGHBORHOOD_R2
import TOD6_OTHER_END_ACTUAL_C30R_FIXED_NUMERIC_DERIVATIVE_ON_AN_OPEN_REAL_TIME_INTERVAL_FORCES_THE_EXACT_TWO_SIDED_INCREMENT_WITH_THE_SAME_CENTER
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

theorem actual_smooth_native_nonaffinity_pays_its_own_jointly_smooth_calibrated_positive_affine_clock
    (κ:(ℝ×(ℝ×ℝ))→ℝ) (h:∀ᶠ z in 𝓝 0,ContDiffAt ℝ ∞ κ z):
    ∃ r a:(ℝ×(ℝ×ℝ))→ℝ,
      (∀ᶠ y in 𝓝 (0:ℝ×ℝ),r (0,y)=0 ∧ a (0,y)=1) ∧
      ∀ᶠ z in 𝓝 0,ContDiffAt ℝ ∞ r z ∧ ContDiffAt ℝ ∞ a z ∧ 0<a z ∧
        HasDerivAt (fun t=>r (t,z.2)) (a z) z.1 ∧
        HasDerivAt (fun t=>a (t,z.2)) (κ z*a z) z.1:=by
  obtain ⟨K,Ks,eqK⟩:=actual_affine_local_coefficient_extension_on_finite_dimensional_space κ h
  let V:((ℝ×(ℝ×ℝ))×(ℝ×ℝ))→((ℝ×(ℝ×ℝ))×(ℝ×ℝ)):=fun z=>((1,(0,0)),(K z.1*z.2.1,z.2.1))
  have vs:ContDiff ℝ ∞ V:=by dsimp [V];fun_prop
  let x:(ℝ×ℝ)→((ℝ×(ℝ×ℝ))×(ℝ×ℝ)):=fun y=>((0,y),(1,0))
  obtain ⟨U,τ,Φ,W,Uo,X,hτ,φ0,ode,Wo,w0,sub,φs⟩:=
    Tod4.actualS1_smooth_native_inward_direction_field_owns_its_true_local_flow V vs (x 0)
  let I:=Ioo (-τ) τ
  have zeroIn:(0:ℝ)∈I:=⟨by linarith, hτ⟩
  let q: (ℝ×(ℝ×ℝ))→((ℝ×(ℝ×ℝ))×(ℝ×ℝ))×ℝ:=fun z=>(x z.2,z.1)
  have qs:ContDiff ℝ ∞ q:=by dsimp [q,x];fun_prop
  have iw:∀ᶠ z in 𝓝 (0:ℝ×(ℝ×ℝ)),q z∈W:=(Wo.preimage qs.continuous).mem_nhds w0
  have launch:∀ᶠ y in 𝓝 (0:ℝ×ℝ),x y∈U:=(Uo.preimage (show Continuous x by dsimp [x];fun_prop)).mem_nhds X
  let r:=fun z:ℝ×(ℝ×ℝ)=>(Φ (q z)).2.2
  let a:=fun z:ℝ×(ℝ×ℝ)=>(Φ (q z)).2.1
  have at0 (y:ℝ×ℝ) (hy:x y∈U):r (0,y)=0∧a (0,y)=1:=by
    change (Φ (x y,0)).2.2=0∧(Φ (x y,0)).2.1=1
    rw [φ0 _ hy];exact ⟨rfl,rfl⟩
  have regular(z:ℝ×(ℝ×ℝ)) (hz:q z∈W):ContDiffAt ℝ ∞ r z∧ContDiffAt ℝ ∞ a z:=by
    have pp:=((φs (q z) hz).contDiffAt (Wo.mem_nhds hz)).comp z qs.contDiffAt
    exact ⟨pp.snd.snd,pp.snd.fst⟩
  have a0:a (0:ℝ×(ℝ×ℝ))=1:=(at0 0 X).2
  have pos:∀ᶠ z in 𝓝 (0:ℝ×(ℝ×ℝ)),0<a z:=by
    exact (regular 0 w0).2.continuousAt.eventually (Ioi_mem_nhds (show 0<a (0:ℝ×(ℝ×ℝ)) by rw [a0];norm_num))
  have nc (y:ℝ×ℝ) (hy:x y∈U) (t:ℝ) (ht:t∈I):(Φ (x y,t)).1=(t,y):=by
    have d:=fun u (hu:u∈I)=>ode (x y) hy u hu
    have dh (u:ℝ) (hu:u∈I):HasDerivAt (fun v=>(Φ (x y,v)).1.1) 1 u:=(d u hu).fst.fst
    have dx (u:ℝ) (hu:u∈I):HasDerivAt (fun v=>(Φ (x y,v)).1.2.1) 0 u:=(d u hu).fst.snd.fst
    have dy (u:ℝ) (hu:u∈I):HasDerivAt (fun v=>(Φ (x y,v)).1.2.2) 0 u:=(d u hu).fst.snd.snd
    have ch:=actual_constant_time_derivative_pays_both_endpoints_of_the_same_open_clock_interval _ _ _ _ dh zeroIn ht
    have cx:=actual_constant_time_derivative_pays_both_endpoints_of_the_same_open_clock_interval _ _ _ _ dx zeroIn ht
    have cy:=actual_constant_time_derivative_pays_both_endpoints_of_the_same_open_clock_interval _ _ _ _ dy zeroIn ht
    apply Prod.ext
    · simpa [φ0 (x y) hy,x] using ch
    · apply Prod.ext
      · simpa [φ0 (x y) hy,x] using cx
      · simpa [φ0 (x y) hy,x] using cy
  refine ⟨r,a,launch.mono at0,?_⟩
  filter_upwards [iw,pos,eqK] with z wz az kz
  have mem:=sub wz
  have der:=ode (x z.2) mem.1 z.1 mem.2
  refine ⟨(regular z wz).1,(regular z wz).2,az,der.snd.snd,?_⟩
  have dA:HasDerivAt (fun t=>a (t,z.2)) (K ((Φ (x z.2,z.1)).1)*a z) z.1:=der.snd.fst
  rw [nc z.2 mem.1 z.1 mem.2,show (z.1,z.2)=z from rfl,kz] at dA
  exact dA
end
end EMClassification
#print axioms EMClassification.actual_smooth_native_nonaffinity_pays_its_own_jointly_smooth_calibrated_positive_affine_clock
