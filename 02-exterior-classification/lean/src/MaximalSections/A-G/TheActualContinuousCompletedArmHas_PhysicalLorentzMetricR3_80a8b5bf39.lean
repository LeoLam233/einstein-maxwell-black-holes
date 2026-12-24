import C30RSeatEndsTheTrueCompletedGaussianArmAndItsVerySameNormalExponentialGiveANegativePhysicalSquaredLengthForTheLogarithmicVelocityAtEveryNearbyPositivePointWithoutABoundOnItsOldCutHeightR2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ClassificationInput WedgeEdge Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

private def armScreen (v:Ω):E:=v.1 • eAxis 2+v.2 • eAxis 3

/-- The positive physical quadrant, not an imaginary spacetime event at
its omitted vertex, prohibits a negative plane for the limiting metric.
Determinant nonvanishing of the very same completion then excludes a
screen radical. -/
theorem c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block
    {M S C:Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    [TopologicalSpace C] [ChartedSpace Ω C] [IsManifold 𝓘(ℝ,Ω) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)
    (D:ActualNativeGaussianFermiWriter H J κ T i) :
    let p:=nativeArmOriginalCenter i
    (∀v:Ω,v≠0→0<chartB D.G p (armScreen v) (armScreen v))∧
    ∀u v:E,chartB D.G p u v=(u 0*v 1+u 1*v 0)/2+
      chartB D.G p (armScreen (u 2,u 3)) (armScreen (v 2,v 3)) := by
  classical
  intro p
  let n:E:=eAxis 0-eAxis 1
  let A:=chartB D.G
  have p0:p 0=0:=by simp [p,nativeArmOriginalCenter,axisRead,eAxis]
  have p1:p 1=0:=by simp [p,nativeArmOriginalCenter,axisRead,eAxis]
  obtain ⟨f,h,s,GG,fs,hs,sym⟩:=D.form
  have ss (x u v:E):A x u v=A x v u:=by
    change chartB D.G x u v=chartB D.G x v u
    rw [chartB_eval,chartB_eval,Finset.sum_comm]
    congr 1
    funext j
    apply Finset.sum_congr rfl
    intro k _
    rw [sym x k j,mul_comm (u k) (v j)]
  have axis₀:D.G p 0 0=0 ∧ D.G p 1 1=0 ∧ D.G p 0 1=1/2 ∧ D.G p 1 0=1/2 ∧
      D.G p 0 2=0 ∧ D.G p 0 3=0 ∧ D.G p 1 2=0 ∧ D.G p 1 3=0 := by
    rw [GG]
    simp [gncActualCompletedMetricMatrix,gncActualCompletedMetricValue,gncQuadrantMetricValue,
      gncActualCornerReadVelocity,axisRead,p0,p1,eAxis]
  have frame(u v:E):A p u v=(u 0*v 1+u 1*v 0)/2+
      A p (armScreen (u 2,u 3)) (armScreen (v 2,v 3)):=by
    change chartB D.G p u v=_ 
    simp only [A,chartB_eval,Fin.sum_univ_four,axis₀.1,axis₀.2.1,axis₀.2.2.1,axis₀.2.2.2.1,
      axis₀.2.2.2.2.1,axis₀.2.2.2.2.2.1,axis₀.2.2.2.2.2.2.1,axis₀.2.2.2.2.2.2.2]
    have f20:D.G p 2 0=0:=(sym p 2 0).trans axis₀.2.2.2.2.1
    have f30:D.G p 3 0=0:=(sym p 3 0).trans axis₀.2.2.2.2.2.1
    have f21:D.G p 2 1=0:=(sym p 2 1).trans axis₀.2.2.2.2.2.2.1
    have f31:D.G p 3 1=0:=(sym p 3 1).trans axis₀.2.2.2.2.2.2.2
    simp [armScreen,eAxis,f20,f30,f21,f31]
    <;> ring
  have nnn:A p n n = -1:=by
    rw [frame n n]
    simp [n,armScreen,eAxis]
    <;> ring
  have block(v:Ω):A p (armScreen v) n=0:=by
    rw [frame (armScreen v) n]
    simp [n,armScreen,eAxis]
  have cont(u v:E):ContinuousAt (fun x:E=>A x u v) p:=by
    have g(i j:Ix4):ContinuousAt (fun x:E=>D.G x i j) p:=
      (D.differentiable i j).1.continuousOn.continuousAt (D.O.isOpen.mem_nhds D.center)
    have G(i j:Ix4):ContinuousAt (fun x:E=>D.G x i j*(u i*v j)) p:=(g i j).mul continuousAt_const
    change ContinuousAt (fun x:E=>chartB D.G x u v) p
    simp only [chartB_eval,Fin.sum_univ_four]
    repeat first | apply ContinuousAt.add | exact G _ _
  have news(v:Ω):0≤A p (armScreen v) (armScreen v):=by
    by_contra! neg
    let u:=armScreen v
    let q:ℝ→E:=fun t=>p+t • (eAxis 0+eAxis 1)
    have q0:q 0=p:=by simp [q]
    have cq:Continuous q:=continuous_const.add (continuous_id.smul continuous_const)
    have tend:Tendsto q (𝓝 0) (𝓝 p):=q0 ▸ cq.continuousAt.tendsto
    let F₀:=fun x:E=>A x n n*A x u u-(A x u n)^2
    have Fp:0<F₀ p:=by
      dsimp only [F₀]
      rw [nnn,block v]
      change 0<(-1)*A p u u-0^2
      nlinarith only [neg]
    have FC:ContinuousAt F₀ p:=((cont n n).mul (cont u u)).sub ((cont u n).pow 2)
    have L:∀ᶠ t:ℝ in 𝓝 0,q t∈D.O∧A (q t) n n<0∧0<F₀ (q t):=by
      have nf:A p n n<0:=nnn.trans_lt (by norm_num)
      filter_upwards [tend.eventually (D.O.isOpen.mem_nhds D.center),
        tend.eventually ((cont n n).eventually (Iio_mem_nhds nf)),
        tend.eventually (FC.eventually (Ioi_mem_nhds Fp))] with t a b c
      exact ⟨a,b,c⟩
    obtain ⟨r,rp,inc⟩:=Metric.mem_nhds_iff.mp L
    let t:=r/2
    have tp:0<t:=half_pos rp
    have tb:t∈Metric.ball (0:ℝ) r:=by rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg tp.le];exact half_lt_self rp
    obtain ⟨go,nn,dd⟩:=inc tb
    have first:0<q t 0:=by simpa [q,p0,eAxis] using tp
    have second:0<q t 1:=by simpa [q,p1,eAxis] using tp
    let I:=actualArmSpacetimeRead J κ i
    let z:=q t
    let Y:E→L[ℝ]TVec (I z):=mfderiv NativeSpaceTimeModel STModel I z
    obtain ⟨_,_,same,_⟩:=D.raw z go first second
    have price(a b:E):A z a b=H.g (I z) (Y a) (Y b):=by
      calc
       _ = chartB (restMassActualNativeSpacetimeTensorPull I H.g) z a b:=by
         simp only [A,chartB_eval,same,I]
       _ = _:=Tod3.Recovery.actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings H.g I z a b
    let α:=A z u n/A z n n
    let U:=u-α • n
    have per:A z n U=0:=by
      dsimp only [U,α]
      simp only [map_sub,map_smul,smul_eq_mul,ss z n u]
      rw [div_mul_cancel₀ _ nn.ne,sub_self]
    have top:A z U U*A z n n = F₀ z := by
      dsimp only [F₀,U,α]
      simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,ss z n u]
      have nn0 : A z n n≠0 := (show A z n n<0 from nn).ne
      field_simp [nn0]
      <;> ring
    have ng:A z U U<0:=by
      by_contra! pos
      exact dd.not_ge (top ▸ mul_nonpos_of_nonneg_of_nonpos pos nn.le)
    have tneg:H.g (I z) (Y n) (Y n)<0:=(price n n).symm ▸ nn
    have nz:Y n≠0:=by
      intro z0
      rw [z0] at tneg
      exact (lt_irrefl (0:ℝ)) (by simpa only [map_zero,_root_.zero_apply] using tneg)
    have orth:H.g (I z) (Y n) (Y U)=0:=(price n U).symm ▸ per
    have res:=actualLorentz_causalPerp_nonnegative H.g H.lorentz (I z) (Y n) (Y U) nz tneg.le orth
    exact (not_le_of_gt ng) ((price U U) ▸ res)
  refine ⟨?_,frame⟩
  intro v vNZ
  have hv:=news v
  rcases hv.eq_or_lt with h | h
  · have z0 : A p (armScreen v) (armScreen v)=0 := h.symm
    have rad(w:Ω):A p (armScreen v) (armScreen w)=0:=by
      let d:=A p (armScreen v) (armScreen w)
      let c:=A p (armScreen w) (armScreen w)
      have cp:0≤c:=news w
      by_contra dv
      let t:ℝ:= -d/(c+1)
      have e:armScreen (v+t • w)=armScreen v+t • armScreen w:=by
        simp [armScreen,add_smul,smul_add,smul_smul]
        abel
      have ssq:A p (armScreen (v+t • w)) (armScreen (v+t • w))=t^2*c+2*t*d:=by
        rw [e]
        simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,z0,ss p (armScreen w) (armScreen v)]
        dsimp only [c,d]
        ring
      have qeq:(t^2*c+2*t*d)*(c+1)^2=-(d^2*(c+2)):=by
        dsimp [t]
        field_simp [show c+1≠0 by positivity]
        <;> ring
      have hp:0<d^2*(c+2):=mul_pos (sq_pos_of_ne_zero dv) (by positivity)
      have qn:=news (v+t • w)
      rw [ssq] at qn
      have bad:=mul_nonneg qn (sq_nonneg (c+1))
      linarith only [bad,qeq,hp]
    let Z:=armScreen v
    have all(u:E):A p u Z=0:=by
      rw [ss p u Z,frame Z u]
      have zread : Z 0=0 ∧ Z 1=0 ∧ Z 2=v.1 ∧ Z 3=v.2 := by simp [Z,armScreen,eAxis]
      rw [zread.1,zread.2.1,zread.2.2.1,zread.2.2.2,zero_mul,zero_mul,add_zero,zero_div,zero_add]
      exact rad (u 2,u 3)
    have coords(j:Ix4):chartB D.G p (eAxis j) Z=(D.G p *ᵥ (fun k:Ix4=>Z k)) j:=by
      rw [chartB_eval,Matrix.mulVec,dotProduct]
      simp [eAxis,mul_assoc]
    have mv:D.G p *ᵥ (fun k:Ix4=>Z k)=0:=by
      funext j
      rw [←coords j]
      exact all (eAxis j)
    have ND:IsUnit (D.G p).det:=isUnit_iff_ne_zero.mpr (D.negative p D.center).ne
    have k:=congrArg (fun w:Ix4→ℝ=>(D.G p)⁻¹ *ᵥ w) mv
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ ND,Matrix.one_mulVec,Matrix.mulVec_zero] at k
    have zp:Z=0:=by ext j;exact congrFun k j
    have a0:v.1=0:=by simpa [Z,armScreen,eAxis] using congrArg (fun q:E=>q 2) zp
    have b0:v.2=0:=by simpa [Z,armScreen,eAxis] using congrArg (fun q:E=>q 3) zp
    exact (vNZ (Prod.ext a0 b0)).elim
  · exact h

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block
