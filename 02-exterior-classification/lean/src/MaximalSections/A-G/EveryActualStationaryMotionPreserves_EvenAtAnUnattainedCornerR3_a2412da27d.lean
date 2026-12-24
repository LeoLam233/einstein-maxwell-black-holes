import C30RTod5TheActualMixedEndNormalBlockHasItsLiteralRindlerValueAtEveryAngleOfEachOriginalReceivingRoom

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

private theorem screenScalar_cont (g:Cov2)(O:Set E)
    (sm:∀i j,ContinuousOn (fun z=>g z i j) O)(u v:E):
    ContinuousOn (fun p=>chartB g p u v) O:=by
  have eq:(fun p=>chartB g p u v)=(fun p:E=>∑i:Ix4,v i*(∑j:Ix4,u j*g p j i)):=by
    funext p
    conv_lhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,chartB_axes,smul_eq_mul,mul_assoc]
  rw [eq]
  exact continuousOn_finsetSum _ (fun i _=>continuousOn_const.mul (continuousOn_finsetSum _ (fun j _=>continuousOn_const.mul (sm j i))))

/-- The metric on the angle is genuinely preserved by every stationary
time, not merely by a time that returns the label. Take the equality
on the original physical side before taking its unique scalar limit
at either true or completed normal origin. -/
theorem c30rTod5_the_actual_mixed_stationary_action_preserves_the_identical_zero_screen_under_its_true_moving_angular_jacobian
    (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C]
    (G:Ω×C→M)(κ s η:ℝ)(ηp:0<η)
    (P:C→C)(PC:Continuous P)
    (flight:∀z∈truePositiveNormalSquare η,∀y:C,
      clockedOriginalNormalMove κ s z∈truePositiveNormalSquare η→
      H.flow.eval s (G (z,y))=G (clockedOriginalNormalMove κ s z,P y))
    {i j:C}(A:OriginalCountedPhysicalRindlerPatch H G κ i)(B:OriginalCountedPhysicalRindlerPatch H G κ j)
    (y:C)(ay:y∈A.near)(by₀:P y∈B.near)
    (dσ:DifferentiableAt ℝ (B.θ ∘ P ∘ A.θ.symm:Ω→Ω) (A.θ y)):
    let D:= fderiv ℝ (B.θ ∘ P ∘ A.θ.symm:Ω→Ω) (A.θ y)
    ∀u v:Ω,
        c30rTod5GenuineMixedLimitingAngularGram B.g (B.θ (P y)) (D u) (D v)=
        c30rTod5GenuineMixedLimitingAngularGram A.g (A.θ y) u v :=by
  intro D u v
  let a:=A.θ y
  let b:=B.θ (P y)
  let σ:Ω→Ω:=B.θ ∘ P ∘ A.θ.symm
  let L:=c30rTod5GenuineMixedAngularInjection
  let β:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
  let μ:=Real.exp (κ*s)
  let ν:=Real.exp (-(κ*s))
  have mp:0<μ:=Real.exp_pos _
  have vp:0<ν:=Real.exp_pos _
  let N:E→L[ℝ]E:= (μ • (axisRead 0)).smulRight (eAxis 0)+(ν • (axisRead 1)).smulRight (eAxis 1)
  let F:E→E:=fun w=>N w+L (σ (β w))
  let I(r:ℝ):E:=r • eAxis 0+r • eAxis 1+L a
  let J(r:ℝ):E:=(μ*r) • eAxis 0+(ν*r) • eAxis 1+L b
  have lifts(z:Ω):(L z) 0=0 ∧ (L z) 1=0 ∧ β (L z)=z:=by
    rcases z with ⟨w,v⟩
    simp [L,β,c30rTod5GenuineMixedAngularInjection,axisRead,eAxis]
  have ni(w:E):
      (F w) 0=μ*w 0 ∧ (F w) 1=ν*w 1 ∧ β (F w)=σ (β w):=by
    have q:=lifts (σ (β w))
    have k₀:(N w) 0=μ*w 0:=by simp [N,axisRead,eAxis]
    have k₁:(N w) 1=ν*w 1:=by simp [N,axisRead,eAxis]
    have k₂:β (N w)=0:=by simp [β,N,axisRead,eAxis]
    change (N w) 0+(L (σ (β w))) 0=μ*w 0 ∧
      (N w) 1+(L (σ (β w))) 1=ν*w 1 ∧ β (N w+L (σ (β w)))=σ (β w)
    simp only [k₀,k₁,q.1,q.2.1,add_zero,map_add,k₂,zero_add,q.2.2,and_self]
  have ii(r:ℝ):(I r) 0=r ∧ (I r) 1=r ∧ β (I r)=a:=by
    have h:=lifts a
    dsimp only [I]
    simp [β,axisRead,eAxis,h.1,h.2.1,show ((L a) 2,(L a) 3)=a from h.2.2]
  have jj(r:ℝ):(J r) 0=μ*r ∧ (J r) 1=ν*r ∧ β (J r)=b:=by
    have h:=lifts b
    dsimp only [J]
    simp [β,axisRead,eAxis,h.1,h.2.1,show ((L b) 2,(L b) 3)=b from h.2.2]
  have Fj(r:ℝ):F (I r)=J r:=by
    change N (I r)+L (σ (β (I r)))=J r
    rw [(ii r).2.2]
    have h:σ a=b:=congrArg (B.θ ∘ P) (A.θ.left_inv (A.use ay))
    rw [h]
    change (μ*(I r) 0) • eAxis 0+(ν*(I r) 1) • eAxis 1+L b=J r
    rw [(ii r).1,(ii r).2.1]
  have iz:I 0=L a:=by simp [I]
  have jz:J 0=L b:=by simp [J]
  have iO:I 0∈A.O:=iz.symm ▸ A.in_chart (A.foot y ay)
  have jO:J 0∈B.O:=jz.symm ▸ B.in_chart (B.foot (P y) by₀)
  have ic:Continuous I:=(continuous_id.smul continuous_const).add
    (continuous_id.smul continuous_const) |>.add continuous_const
  have jc:Continuous J:=((continuous_const.mul continuous_id).smul continuous_const).add
    ((continuous_const.mul continuous_id).smul continuous_const) |>.add continuous_const
  let U:=L u
  let V:=L v
  let U':=L (D u)
  let V':=L (D v)
  let f(r:ℝ):ℝ:=chartB A.g (I r) U V
  let h(r:ℝ):ℝ:=chartB B.g (J r) U' V'
  have fC:ContinuousAt f 0:=
    ((screenScalar_cont A.g A.O (fun a b=>(A.smooth a b).1.continuousOn) U V).continuousAt
      (A.O.isOpen.mem_nhds iO)).comp ic.continuousAt
  have hC:ContinuousAt h 0:=
    ((screenScalar_cont B.g B.O (fun a b=>(B.smooth a b).1.continuousOn) U' V').continuousAt
      (B.O.isOpen.mem_nhds jO)).comp jc.continuousAt
  have up:∀ᶠ r:ℝ in 𝓝 (0:ℝ),r<η ∧ μ*r<η ∧ ν*r<η:=by
    have upper(t:ℝ): ∀ᶠ r:ℝ in 𝓝 (0:ℝ),t*r<η:=
      (continuous_const.mul continuous_id).continuousAt.eventually
        (isOpen_Iio.eventually_mem (show t*0∈Iio η by simpa using ηp))
    exact (upper 1).and ((upper μ).and (upper ν)) |>.mono (fun r q=>⟨by simpa using q.1,q.2⟩)
  have near:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r ∧ r<η ∧ μ*r<η ∧ ν*r<η ∧ I r∈A.O ∧ J r∈B.O:=by
    filter_upwards [self_mem_nhdsWithin,
      (up.filter_mono nhdsWithin_le_nhds),
      ((ic.continuousAt.eventually (A.O.isOpen.eventually_mem iO)).filter_mono nhdsWithin_le_nhds),
      ((jc.continuousAt.eventually (B.O.isOpen.eventually_mem jO)).filter_mono nhdsWithin_le_nhds)] with r rp ⟨rη,μη,νη⟩ ip jp
    exact ⟨rp,rη,μη,νη,ip,jp⟩
  have same:f=ᶠ[𝓝[>] (0:ℝ)] h:=by
    filter_upwards [near] with r ⟨rp,rη,μη,νη,ip,jp⟩
    let p:=I r
    have Fp:F p=J r:=Fj r
    have px:β p=a:=(ii r).2.2
    have ds:DifferentiableAt ℝ σ (β p):=px.symm ▸ dσ
    have fd:HasFDerivAt F (N+L.comp ((fderiv ℝ σ (β p)).comp β)) p:=
      N.hasFDerivAt.add (L.hasFDerivAt.comp p (ds.hasFDerivAt.comp p β.hasFDerivAt))
    have mapAng(z:Ω):fderiv ℝ F p (L z)=L (D z):=by
      rw [fd.fderiv]
      have A₀:N (L z)=0:=by
        change (μ*(L z) 0) • eAxis 0+(ν*(L z) 1) • eAxis 1=_
        simp [(lifts z).1,(lifts z).2.1]
      change N (L z)+L ((fderiv ℝ σ (β p)) (β (L z)))=_
      rw [A₀,zero_add,(lifts z).2.2,px]
    have aT:a∈A.θ.target:=A.θ.map_source (A.use ay)
    have al:A.θ.symm (β p)=y:=by rw [px,A.θ.left_inv (A.use ay)]
    have con:ContinuousAt (fun w:E=>P (A.θ.symm (β w))) p:=by
      have m:ContinuousAt (A.θ.symm:Ω→C) (β p):=A.θ.continuousAt_symm (px.symm ▸ aT)
      exact PC.continuousAt.comp (m.comp β.continuous.continuousAt)
    have live:∀ᶠ w:E in 𝓝 p,
        (w 0,w 1)∈truePositiveNormalSquare η ∧ ((F w) 0,(F w) 1)∈truePositiveNormalSquare η:=by
      have O:IsOpen (truePositiveNormalSquare η):=isOpen_Ioo.prod isOpen_Ioo
      have A₀:(p 0,p 1)∈truePositiveNormalSquare η:=by
        rw [(ii r).1,(ii r).2.1]
        exact ⟨⟨rp,rη⟩,⟨rp,rη⟩⟩
      have B₀:((F p) 0,(F p) 1)∈truePositiveNormalSquare η:=by
        rw [Fp,(jj r).1,(jj r).2.1]
        exact ⟨⟨mul_pos mp rp,μη⟩,⟨mul_pos vp rp,νη⟩⟩
      have ab:Continuous (fun w:E=>(w 0,w 1)):=((axisRead 0).continuous).prodMk (axisRead 1).continuous
      exact (ab.continuousAt.eventually (O.eventually_mem A₀)).and
        ((ab.continuousAt.comp fd.continuousAt).eventually (O.eventually_mem B₀))
    have ys:P (A.θ.symm (β p))∈B.near:=by rw [al];exact by₀
    have eq:(H.flow.eval s ∘ A.X)=ᶠ[𝓝 p](B.X∘F):=by
      filter_upwards [live,A.O.isOpen.eventually_mem ip,fd.continuousAt.eventually (B.O.isOpen.eventually_mem (Fp.symm ▸ jp)),
        (con.eventually (B.open_near.eventually_mem ys))] with w ⟨wA,wB⟩ ao bo yb
      have n:((F w) 0,(F w) 1)=clockedOriginalNormalMove κ s (w 0,w 1):=Prod.ext (ni w).1 (ni w).2.1
      have L':B.θ.symm (β (F w))=P (A.θ.symm (β w)):=by
        rw [(ni w).2.2]
        exact B.θ.left_inv (B.use yb)
      have move:=flight (w 0,w 1) wA (A.θ.symm (β w)) (n ▸ wB)
      change H.flow.eval s (A.X w)=B.X (F w)
      rw [(A.positive_room w ao wA.1.1 wA.2.1).2.2.1,(B.positive_room (F w) bo wB.1.1 wB.2.1).2.2.1]
      change H.flow.eval s (G ((w 0,w 1),A.θ.symm (β w)))=G (((F w) 0,(F w) 1),B.θ.symm (β (F w)))
      rw [n,L']
      exact move
    have rA:=A.positive_room p ip ((ii r).1.symm ▸ rp) ((ii r).2.1.symm ▸ rp)
    have rB:=B.positive_room (F p) (Fp.symm ▸ jp)
      (show 0<(F p) 0 by rw [Fp,(jj r).1];exact mul_pos mp rp)
      (show 0<(F p) 1 by rw [Fp,(jj r).2.1];exact mul_pos vp rp)
    obtain ⟨_,_,_,sm,_⟩:=
      a_full_rank_actual_fermi_coordinate_writer_gives_a_smooth_ambient_inverse_of_the_same_physical_map_at_its_actual_source B.X (F p) rB.1
    let g:=restMassActualNativeSpacetimeTensorPull B.X H.g
    have Df:=fd.differentiableAt
    have pull:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
      B.X (H.flow.eval s∘A.X) H.g F p Df (sm.mdifferentiableAt (by simp)) eq
    have stationary:=a_stationary_translate_of_every_original_material_room_reads_the_same_two_physical_fields_in_its_unchanged_coordinate_columns H A.X s
    have Ap:A.g p=actualCoordinatePull F g p:=(rA.2.2.2.1.trans (congrFun stationary.1 p).symm).trans pull
    have Bp:g (F p)=B.g (F p):=rB.2.2.2.1.symm
    have vA:chartB A.g p U V=chartB (actualCoordinatePull F g) p U V:=
      congrArg (fun X:Matrix Ix4 Ix4 ℝ=>chartB (fun _=>X) p U V) Ap
    have vB:chartB g (F p) U' V'=chartB B.g (F p) U' V':=
      congrArg (fun X:Matrix Ix4 Ix4 ℝ=>chartB (fun _=>X) (F p) U' V') Bp
    have formula(w z:E):chartB (actualCoordinatePull F g) p w z=
        chartB g (F p) (fderiv ℝ F p w) (fderiv ℝ F p z):=by
      rw [←sum_smul_eAxis w,←sum_smul_eAxis z]
      simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,chartB_axes,actual_coordinatePull_chartB F _ p Df]
    change chartB A.g p U V=chartB B.g (J r) U' V'
    rw [vA,formula,show fderiv ℝ F p U=U' from mapAng u,show fderiv ℝ F p V=V' from mapAng v,vB,Fp]
  have result:f 0=h 0:=tendsto_nhds_unique (fC.tendsto.mono_left nhdsWithin_le_nhds)
      ((hC.tendsto.mono_left nhdsWithin_le_nhds).congr' same.symm)
  change chartB B.g (L b) U' V'=chartB A.g (L a) U V
  simpa only [f,h,iz,jz] using result.symm
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_mixed_stationary_action_preserves_the_identical_zero_screen_under_its_true_moving_angular_jacobian
