import INPUT_FOUNDATION
import GEODESIC_ACTUAL_NORMAL_STATION
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4

/-! On one genuine smooth old physical reference, the normalized
Killing column is obtained by differentiating the original complete
stationary motion. Both its pairings and the radial/angular pairings
of the same old metric are jointly smooth in the written coordinates,
including physical radial zero. No final graph clock occurs. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_a_single_true_old_physical_reference_registers_the_smooth_undivided_quotient_and_every_regular_row_in_its_own_joint_radial_angle_coordinates
    {P:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H:ClassificationInput (M:=M) (S:=S)) (α:ℝ) (J:P→M) (O:Set P) (op:IsOpen O) (p:M)
    (room:∀z∈O,J z∈(extChartAt STModel p).source)
    (js:ContMDiffOn 𝓘(ℝ,P) STModel ∞ J O) :
    let T:=fun z=>α • H.T (J z)
    let dJ:=fun z=>mfderiv 𝓘(ℝ,P) STModel J z
    let f:=fun z=> -(H.g (J z) (T z) (T z))
    let G:=fun z a b=>H.g (J z) (dJ z a) (dJ z b)
    let B:=fun z a=>H.g (J z) (T z) (dJ z a)
    ContDiffOn ℝ 1 f O ∧ ∀a b:P,
       ContDiffOn ℝ 1 (fun z=>G z a b) O ∧ ContDiffOn ℝ 1 (fun z=>B z a) O ∧
       ContDiffOn ℝ 1 (fun z=>f z*G z a b+B z a*B z b) O := by
  intro T dJ f G B
  let e:=extChartAt STModel p
  let Z:=e∘J
  let R:=fun w:ℝ×P=>H.flow.eval (α*w.1) (J w.2)
  let W:=e∘R
  let k:=fun z:P=>fderiv ℝ W (0,z) (1,0)
  let c:=fun (z:P)=>chartB (coordTensor H.g p) (Z z)
  have zmd(z:P)(hz:z∈O):ContMDiffAt 𝓘(ℝ,P) STModel ∞ J z:= (js z hz).contMDiffAt (op.mem_nhds hz)
  have es(z:P)(hz:z∈O):ContMDiffAt STModel STModel ∞ e (J z):=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using room z hz)
  have Zs(z:P)(hz:z∈O):ContDiffAt ℝ ∞ Z z:=contMDiffAt_iff_contDiffAt.mp ((es z hz).comp z (zmd z hz))
  have rt(z:P):R (0,z)=J z:=by simp [R,H.flow.zero]
  have ws(z:P)(hz:z∈O):ContDiffAt ℝ ∞ W (0,z):=by
    have fs:ContMDiffAt 𝓘(ℝ,ℝ×P) RModel ∞ (fun w:ℝ×P=>α*w.1) (0,z):=
      contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
    have ps:ContMDiffAt 𝓘(ℝ,ℝ×P) 𝓘(ℝ,P) ∞ (Prod.snd:ℝ×P→P) (0,z):=
      contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
    have read:ContMDiffAt 𝓘(ℝ,ℝ×P) STModel ∞ R (0,z):=
      H.flow_smooth.contMDiffAt.comp (0,z) (fs.prodMk ((zmd z hz).comp (0,z) ps))
    have ec:ContMDiffAt STModel STModel ∞ e (R (0,z)):=(rt z).symm ▸ es z hz
    exact contMDiffAt_iff_contDiffAt.mp (ec.comp (0,z) read)
  have ks(z:P)(hz:z∈O):ContDiffAt ℝ 1 k z:=by
    have b:ContDiffAt ℝ 1 (fun v:P=>((0:ℝ),v)) z:=by fun_prop
    exact (((ws z hz).fderiv_right (m:=1) (by simp)).comp z b).clm_apply contDiffAt_const
  have Js(z:P)(hz:z∈O):ContDiffAt ℝ 1 (fderiv ℝ Z) z:=(Zs z hz).fderiv_right (m:=1) (by simp)
  have col(z:P)(hz:z∈O)(a:P):fderiv ℝ Z z a=chartForward p (J z) (dJ z a):=by
    have v:=mfderiv_comp_apply z ((es z hz).mdifferentiableAt (by simp)) ((zmd z hz).mdifferentiableAt (by simp)) a
    rw [mfderiv_eq_fderiv] at v
    exact v
  have kill(z:P)(hz:z∈O):k z=chartForward p (J z) (T z):=by
    let q:=J z
    let v:=fun t:ℝ=>H.flow.eval t q
    let ψ:=fun t:ℝ=>α*t
    let a:=fun t:ℝ=>(t,z)
    have p0:ψ 0=0:=mul_zero _
    have q0:v 0=q:=H.flow.zero q
    have au:HasDerivAt a (1,0) 0:=(hasDerivAt_id 0).prodMk (hasDerivAt_const 0 z)
    have pu:HasDerivAt ψ α 0:=by
      have h : HasDerivAt (fun t:ℝ=>α * id t) (α*1) 0 := (hasDerivAt_id (0:ℝ)).const_mul α
      simpa only [id_eq,mul_one] using h
    have mv:MDifferentiableAt RModel STModel v 0:=
      (H.complete_generator q).1.contMDiffAt.mdifferentiableAt (by simp)
    have ct:(mfderiv RModel STModel v 0) (1:ℝ)=H.T q:=by
      have h:= (H.complete_generator q).2 0
      change (mfderiv RModel STModel v 0) (1:ℝ)=H.T (H.flow.eval 0 q) at h
      rw [H.flow.zero] at h
      exact h
    have j0:(v∘ψ) 0=q:=by rw [Function.comp_apply,p0,q0]
    have dp:MDifferentiableAt RModel RModel ψ 0:=mdifferentiableAt_iff_differentiableAt.mpr pu.differentiableAt
    have vv:MDifferentiableAt RModel STModel v (ψ 0):=p0.symm ▸ mv
    have m:(mfderiv RModel STModel (v∘ψ) 0) (1:ℝ)=T z:=by
      have row : (mfderiv RModel STModel (v∘ψ) 0) (1:ℝ) =
          (mfderiv RModel STModel v (ψ 0)) ((mfderiv RModel RModel ψ 0) (1:ℝ)) :=
        mfderiv_comp_apply 0 vv dp (1:ℝ)
      have dpsi : (mfderiv RModel RModel ψ 0) (1:ℝ) = α := by
        calc
          _ = (fderiv ℝ ψ 0) (1:ℝ) := by rw [mfderiv_eq_fderiv] <;> rfl
          _ = α := by
            have read := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) pu.hasFDerivAt.fderiv
            change (fderiv ℝ ψ 0) 1=(1:ℝ) • α at read
            simpa only [one_smul] using read
      rw [dpsi,p0] at row
      let L : ℝ →L[ℝ] SpaceTimeModel := mfderiv RModel STModel v 0
      have L1 : L 1 = H.T q := ct
      have La : L α = T z := by
        change L α = α • H.T q
        calc
          L α = L (α • (1:ℝ)) := by rw [smul_eq_mul,mul_one]
          _ = α • L 1 := map_smul L α 1
          _ = _ := congrArg (fun u:SpaceTimeModel=>α • u) L1
      exact row.trans La
    have ex:(W∘a)=e∘(v∘ψ):=rfl
    have L:=((ws z hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 au
    have kv:deriv (W∘a) 0=k z:=L.deriv
    have es':MDifferentiableAt STModel STModel e ((v∘ψ) 0):=j0.symm ▸ (es z hz).mdifferentiableAt (by simp)
    rw [←kv,ex]
    change fderiv ℝ (e∘(v∘ψ)) 0 (1:ℝ)=_
    rw [←mfderiv_eq_fderiv]
    have row : (mfderiv RModel STModel (e∘(v∘ψ)) 0) (1:ℝ) =
        (mfderiv STModel STModel e ((v∘ψ) 0)) ((mfderiv RModel STModel (v∘ψ) 0) (1:ℝ)) :=
      mfderiv_comp_apply 0 es' (vv.comp 0 dp) (1:ℝ)
    exact row.trans (by rw [m,j0] <;> rfl)
  have cs(z:P)(hz:z∈O):ContDiffAt ℝ 1 c z:=
    (((actualChartB_smooth H.g H.g_smooth p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (e.map_source (room z hz)))).comp z (Zs z hz)).of_le (by simp)
  have frame(z:P)(hz:z∈O)(a b:TVec (J z)):
      c z (chartForward p (J z) a) (chartForward p (J z) b)=H.g (J z) a b:=by
    change chartB (coordTensor H.g p) (e (J z)) (chartForward p (J z) a) (chartForward p (J z) b)=_
    rw [chartB_read_at_source _ p (J z) (room z hz),chartBackward_forward p (J z) (room z hz),
      chartBackward_forward p (J z) (room z hz)]
  have ff:ContDiffOn ℝ 1 f O:=by
    intro z hz
    have eq:f=ᶠ[𝓝 z](fun v=> -(c v (k v) (k v))):=(op.eventually_mem hz).mono fun v hv=>by
      change -(H.g (J v) (T v) (T v))= -(c v (k v) (k v))
      rw [kill v hv,frame v hv]
    exact ((((cs z hz).clm_apply (ks z hz)).clm_apply (ks z hz)).neg.congr_of_eventuallyEq eq).contDiffWithinAt
  have gg(a b:P):ContDiffOn ℝ 1 (fun z=>G z a b) O:=by
    intro z hz
    have eq:(fun z=>G z a b)=ᶠ[𝓝 z](fun v=>c v (fderiv ℝ Z v a) (fderiv ℝ Z v b)):=
      (op.eventually_mem hz).mono fun v hv=>by
        change H.g (J v) (dJ v a) (dJ v b)=c v (fderiv ℝ Z v a) (fderiv ℝ Z v b)
        rw [col v hv a,col v hv b,frame v hv]
    exact ((((cs z hz).clm_apply ((Js z hz).clm_apply contDiffAt_const)).clm_apply ((Js z hz).clm_apply contDiffAt_const)).congr_of_eventuallyEq eq).contDiffWithinAt
  have bb(a:P):ContDiffOn ℝ 1 (fun z=>B z a) O:=by
    intro z hz
    have eq:(fun z=>B z a)=ᶠ[𝓝 z](fun v=>c v (k v) (fderiv ℝ Z v a)):=
      (op.eventually_mem hz).mono fun v hv=>by
        change H.g (J v) (T v) (dJ v a)=c v (k v) (fderiv ℝ Z v a)
        rw [kill v hv,col v hv a,frame v hv]
    exact ((((cs z hz).clm_apply (ks z hz)).clm_apply ((Js z hz).clm_apply contDiffAt_const)).congr_of_eventuallyEq eq).contDiffWithinAt
  exact ⟨ff,fun a b=>⟨gg a b,bb a,(ff.mul (gg a b)).add ((bb a).mul (bb b))⟩⟩
end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_true_old_physical_reference_registers_the_smooth_undivided_quotient_and_every_regular_row_in_its_own_joint_radial_angle_coordinates
