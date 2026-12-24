import C30RTod5TheOriginalOuterWeightedFieldsKeepTheirOwnDerivativeAndPureCoefficientUnderTrueRadiusRestrictionsR2
import C30RSeatSpin.OriginalPhysicalOneCommonSmoothCoefficientOnItsGradedNativeADMSlotsOwnsItsTrueWeightedCartesianJetsR2
import integration_tod3.SpinActualNativeAsymptoticConnection

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
local notation "E" => SpaceModel
local notation "SS" => C30RTod5TrueWeightedScalar
local notation "F∞" => Filter.comap (fun x:E=>‖x‖) atTop

private theorem pureFiniteRead
    {I:Type*}[Fintype I](p:E→I→ℝ)(c:I→ℝ)(S:ℝ)(S1:1≤S)
    (near:Tendsto p F∞ (𝓝 c))(paid:∀i,SS S 0 0 (fun x=>p x i))
    (f:(I→ℝ)→ℝ)(W:Set (I→ℝ))(Wo:IsOpen W)(cw:c∈W)(fs:ContDiffOn ℝ ∞ f W):
    ∃ R≥S,SS R 0 0 (fun x=>f (p x)):=by
  obtain ⟨δ,δp,D⟩:=Metric.mem_nhds_iff.mp (Wo.mem_nhds cw)
  let V:=Metric.ball c δ
  let K:=Metric.closedBall c (δ/2)
  have kv:K⊆V:=fun v hv=>Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv).trans_lt
    (by linarith only [δp]))
  have gs:ContDiffOn ℝ ∞ f V:=fs.mono D
  have e:∀ᶠ x in F∞,p x∈K:=near.eventually (closedBall_mem_nhds _ (half_pos δp))
  obtain ⟨T,t⟩:=eventually_atTop.mp (eventually_comap.mp e)
  let R:=max S T
  let O:=restActualExteriorOpen R
  have rs:S≤R:=le_max_left _ _
  have r1:1≤R:=S1.trans rs
  have values:MapsTo p O K:=fun x hx=>t (‖x‖) ((le_max_right _ _).trans hx.le) x rfl
  have ps(i:I):ContDiffOn ℝ ∞ (fun x=>p x i) O:=((paid i).restrict rs).1
  have as:ContDiffOn ℝ ∞ (fun x=>f (p x)) O:=gs.comp (contDiffOn_pi.mpr ps) (fun x hx=>kv (values hx))
  refine ⟨R,rs,C30RTod5TrueWeightedScalar.fromPure as ?_⟩
  exact Tod3.C30RSeatFlux.the_same_smooth_ADM_coefficient_on_its_graded_physical_columns_has_the_true_weighted_orders_in_all_original_cartesian_words
    p (fun _=>0) (fun x=>f (p x)) R r1 0 ps (fun i=>(paid i).toPure)
    f V K Metric.isOpen_ball (isCompact_closedBall _ _) kv gs
    (fun x hx=>by simpa only [pow_zero,one_mul] using values hx)
    (fun x hx y hy=>by simp only [pow_zero,one_mul]) as

private theorem pivotFrameRoom (I:Type*)[Fintype I](m:(I→ℝ)→SpinRealMatrix)(c:I→ℝ)
    (atOne:m c=1)(sm:∀i j,ContDiff ℝ ∞ (fun u=>m u i j)):
    ∃ V:Set (I→ℝ),IsOpen V ∧ c∈V ∧
      (∀i j,ContDiffOn ℝ ∞ (fun z=>actualSpinCoframe (m z) i j) V) ∧
      ∀i j,ContDiffOn ℝ ∞ (fun z=>actualSpinFrame (m z) i j) V:=by
  have c0:0<m c 0 0:=by rw [atOne];simp
  have d0:∀ᶠ z in 𝓝 c,0<m z 0 0:=(sm 0 0).continuous.continuousAt.eventually_const_lt c0
  obtain ⟨a,ap,A⟩:=Metric.mem_nhds_iff.mp d0
  let U:=Metric.ball c a
  have Uc:c∈U:=Metric.mem_ball_self ap
  have p0(z:I→ℝ)(hz:z∈U):0<m z 0 0:=A hz
  have P:ContDiffOn ℝ ∞ (fun z=>cholP (m z)) U:=(sm 0 0).contDiffOn.sqrt (fun z hz=>(p0 z hz).ne')
  have B:ContDiffOn ℝ ∞ (fun z=>cholQ (m z)) U:=
    (sm 0 1).contDiffOn.div P (fun z hz=>(Real.sqrt_pos.mpr (p0 z hz)).ne')
  have C:ContDiffOn ℝ ∞ (fun z=>cholR (m z)) U:=
    (sm 0 2).contDiffOn.div P (fun z hz=>(Real.sqrt_pos.mpr (p0 z hz)).ne')
  have sd:ContDiffOn ℝ ∞ (fun z=>cholS2 (m z)) U:=((sm 1 1).contDiffOn.sub (B.pow 2))
  have c1:0<cholS2 (m c):=by rw [atOne];simp [cholS2,cholQ,cholP]
  have e1:∀ᶠ z in 𝓝 c,z∈U ∧ 0<cholS2 (m z):=
    (show ∀ᶠ z in 𝓝 c,z∈U from Metric.isOpen_ball.mem_nhds Uc).and
      ((sd.contDiffAt (Metric.isOpen_ball.mem_nhds Uc)).continuousAt.eventually_const_lt c1)
  obtain ⟨b,bp,Bs⟩:=Metric.mem_nhds_iff.mp e1
  let U':=Metric.ball c b
  have U'c:c∈U':=Metric.mem_ball_self bp
  have sub:U'⊆U:=fun z hz=>(show z∈U ∧ 0<cholS2 (m z) from Bs hz).1
  have s0(z:I→ℝ)(hz:z∈U'):0<cholS2 (m z):=(show z∈U ∧ 0<cholS2 (m z) from Bs hz).2
  have Sr:ContDiffOn ℝ ∞ (fun z=>cholS (m z)) U':=
    (sd.mono sub).sqrt (fun z hz=>(s0 z hz).ne')
  have T:ContDiffOn ℝ ∞ (fun z=>cholU (m z)) U':=
    ((sm 1 2).contDiffOn.sub ((B.mono sub).mul (C.mono sub))).div Sr
      (fun z hz=>(Real.sqrt_pos.mpr (s0 z hz)).ne')
  have wd:ContDiffOn ℝ ∞ (fun z=>cholW2 (m z)) U':=
    (((sm 2 2).contDiffOn.sub ((C.mono sub).pow 2)).sub (T.pow 2))
  have c2:0<cholW2 (m c):=by rw [atOne];simp [cholW2,cholR,cholU,cholQ,cholS,cholS2,cholP]
  have e2:∀ᶠ z in 𝓝 c,z∈U' ∧ 0<cholW2 (m z):=
    (show ∀ᶠ z in 𝓝 c,z∈U' from Metric.isOpen_ball.mem_nhds U'c).and
      ((wd.contDiffAt (Metric.isOpen_ball.mem_nhds U'c)).continuousAt.eventually_const_lt c2)
  obtain ⟨d,dp,D⟩:=Metric.mem_nhds_iff.mp e2
  let V:=Metric.ball c d
  have sV:V⊆U':=fun z hz=>(show z∈U' ∧ 0<cholW2 (m z) from D hz).1
  have sU:V⊆U:=sV.trans sub
  have w0(z:I→ℝ)(hz:z∈V):0<cholW2 (m z):=(show z∈U' ∧ 0<cholW2 (m z) from D hz).2
  have W:ContDiffOn ℝ ∞ (fun z=>cholW (m z)) V:=(wd.mono sV).sqrt (fun z hz=>(w0 z hz).ne')
  have pn(z:I→ℝ)(hz:z∈V):cholP (m z)≠0:=(Real.sqrt_pos.mpr (p0 z (sU hz))).ne'
  have sn(z:I→ℝ)(hz:z∈V):cholS (m z)≠0:=(Real.sqrt_pos.mpr (s0 z (sV hz))).ne'
  have wn(z:I→ℝ)(hz:z∈V):cholW (m z)≠0:=(Real.sqrt_pos.mpr (w0 z hz)).ne'
  have PP:=P.mono sU
  have BB:=B.mono sU
  have CC:=C.mono sU
  have S':=Sr.mono sV
  have TT:=T.mono sV
  refine ⟨V,Metric.isOpen_ball,Metric.mem_ball_self dp,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact PP | exact BB | exact CC | exact S' | exact TT | exact W | exact contDiffOn_const
  · intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact PP.inv pn | exact BB.neg.div (PP.mul S') (fun z hz=>mul_ne_zero (pn z hz) (sn z hz)) |
      exact ((BB.mul TT).sub (CC.mul S')).div ((PP.mul S').mul W)
        (fun z hz=>mul_ne_zero (mul_ne_zero (pn z hz) (sn z hz)) (wn z hz)) |
      exact S'.inv sn | exact TT.neg.div (S'.mul W) (fun z hz=>mul_ne_zero (sn z hz) (wn z hz)) |
      exact W.inv wn | exact contDiffOn_const

theorem c30rTod5_the_same_conformal_harmonic_Gram_pays_its_true_triangular_frame_and_dual_with_all_pure_order_zero_words
    (g:E→SpinRealMatrix)(S:ℝ)(S1:1≤S)
    (paid:∀i j,SS S 1 1 (fun x=>g x i j-(1:SpinRealMatrix) i j)):
    ∃ R≥S,(∀i j,SS R 0 0 (fun x=>actualSpinCoframe (g x) i j)) ∧
      ∀i j,SS R 0 0 (fun x=>actualSpinFrame (g x) i j):=by
  classical
  let I:=Ix3×Ix3
  let p:E→I→ℝ:=fun x a=>g x a.1 a.2
  let c:I→ℝ:=fun a=>(1:SpinRealMatrix) a.1 a.2
  let J:(I→ℝ)→SpinRealMatrix:=fun M i j=>M (i,j)
  have jsm(i j:Ix3):ContDiff ℝ ∞ (fun u=>J u i j):=
    (ContinuousLinearMap.proj (i,j) : (I→ℝ)→L[ℝ]ℝ).contDiff
  obtain ⟨V,Vo,cV,cSM,fSM⟩:=pivotFrameRoom I J c rfl jsm
  have near:Tendsto p F∞ (𝓝 c):=tendsto_pi_nhds.mpr (fun a=>by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨T,_,small⟩:=(paid a.1 a.2).tailSmall ε ep
    exact (tendsto_comap.eventually_gt_atTop T).mono (fun x hx=>by
      change dist (g x a.1 a.2) ((1:SpinRealMatrix) a.1 a.2)<ε
      rw [Real.dist_eq]
      exact small x hx))
  have P0(a:I):SS S 0 0 (fun x=>p x a):=
    (((paid a.1 a.2).trade).add (C30RTod5TrueWeightedScalar.const S (c a))).congr
      (fun x _=>sub_add_cancel _ _)
  have cPay(a:I):∃ R≥S,SS R 0 0 (fun x=>actualSpinCoframe (g x) a.1 a.2):=
    pureFiniteRead p c S S1 near P0 (fun u=>actualSpinCoframe (J u) a.1 a.2) V Vo cV (cSM a.1 a.2)
  have fPay(a:I):∃ R≥S,SS R 0 0 (fun x=>actualSpinFrame (g x) a.1 a.2):=
    pureFiniteRead p c S S1 near P0 (fun u=>actualSpinFrame (J u) a.1 a.2) V Vo cV (fSM a.1 a.2)
  choose Tc Cge Cf using cPay
  choose Tf Fge Ff using fPay
  let T:I→ℝ:=fun a=>max (Tc a) (Tf a)
  let R:=S+∑a:I,T a
  have T0(a:I):0≤T a:=(zero_le_one.trans (S1.trans (Cge a))).trans (le_max_left _ _)
  have Rs:S≤R:=le_add_of_nonneg_right (Finset.sum_nonneg fun a _=>T0 a)
  have TR(a:I):T a≤R:=(Finset.single_le_sum (fun v _=>T0 v) (Finset.mem_univ a)).trans
    (le_add_of_nonneg_left (zero_le_one.trans S1))
  exact ⟨R,Rs,fun i j=>(Cf (i,j)).restrict ((le_max_left _ _).trans (TR (i,j))),
    fun i j=>(Ff (i,j)).restrict ((le_max_right _ _).trans (TR (i,j)))⟩

#print axioms c30rTod5_the_same_conformal_harmonic_Gram_pays_its_true_triangular_frame_and_dual_with_all_pure_order_zero_words
end
end EMClassification.Tod4
