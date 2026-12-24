import C30RSeatEndsTheGenuineCorotatingExtremeLimitReadsTheOriginalNegativeStationaryNormAndRankOneSharpMetricOnExactlyItsNativeAngularScreenWithoutChangingTheDriftR3
import C30RSeatHorizontalGlobalTensor
namespace EMClassification.C30RSeatEnds
open Set Function Matrix Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.Recovery Filter Topology Tod3.StationaryTransform Tod3.StationaryRicci Tod4
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (Fin 8→ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

def actualSharpEightLambda(p:Y):ℝ:=(1-p 0)/(1+p 0)
def actualSharpEightQ(p:Y):ℝ:=1-actualSharpEightLambda p*p 1
def actualSharpEightD(p:Y):ℝ:=
 let u:=(1-p 1+(p 2)^2+(p 3)^2)/2
 (u+p 0*(1-u))^2+((p 0-1)*p 4/2)^2
def actualSharpEightValue(p:Y):ℝ:=
 let lam0:=actualSharpEightLambda p
 let q:=actualSharpEightQ p
 let d:=actualSharpEightD p
 (d/q)^(-(2/3):ℝ)*d*(p 5-lam0*(2-lam0*p 1)/q^2*(p 6*p 7))

def actualSharpEightOpen:Set Y:={p|0<1+p 0 ∧ 0<actualSharpEightQ p ∧ 0<actualSharpEightD p}

theorem actual_sharp_eight_physical_readings_are_smooth_on_their_true_positive_parameter_room:
 IsOpen actualSharpEightOpen ∧ ContDiffOn ℝ ∞ actualSharpEightValue actualSharpEightOpen ∧
 ∀p:Y,p 0∈Icc (0:ℝ) 1→p 1≤1/2→p∈actualSharpEightOpen:=by
 have hLam{p:Y}(nz:1+p 0≠0):ContDiffAt ℝ ∞ actualSharpEightLambda p:=by
   unfold actualSharpEightLambda;fun_prop (disch:=assumption)
 have hq{p:Y}(nz:1+p 0≠0):ContDiffAt ℝ ∞ actualSharpEightQ p:=
   contDiffAt_const.sub ((hLam nz).mul (by fun_prop))
 have hd:ContDiff ℝ ∞ actualSharpEightD:=by unfold actualSharpEightD;fun_prop
 have own(x:Y)(hx:x∈actualSharpEightOpen):actualSharpEightOpen∈𝓝 x:=by
   have h1: {p:Y|0<1+p 0}∈𝓝 x:=((isOpen_lt continuous_const (continuous_const.add (continuous_apply 0))).mem_nhds hx.1)
   have h2: {p:Y|0<actualSharpEightQ p}∈𝓝 x:=(hq hx.1.ne').continuousAt.tendsto.eventually (Ioi_mem_nhds hx.2.1)
   have h3: {p:Y|0<actualSharpEightD p}∈𝓝 x:=hd.continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds hx.2.2)
   filter_upwards [h1,h2,h3] with q a b c using ⟨a,b,c⟩
 refine ⟨isOpen_iff_mem_nhds.mpr own,?_,?_⟩
 · intro p hp
   have q:=hq hp.1.ne'
   have d:=hd.contDiffAt (x:=p)
   have r:ContDiffAt ℝ ∞ (fun z=>actualSharpEightD z/actualSharpEightQ z) p:=d.div q hp.2.1.ne'
   unfold actualSharpEightValue
   apply ContDiffAt.contDiffWithinAt
   have pow:ContDiffAt ℝ ∞ (fun z=>(actualSharpEightD z/actualSharpEightQ z)^(-(2/3):ℝ)) p:=
     r.rpow_const_of_ne (div_pos hp.2.2 hp.2.1).ne'
   exact (pow.mul d).mul ((by fun_prop : ContDiffAt ℝ ∞ (fun z:Y=>z 5) p).sub
     ((((hLam hp.1.ne').mul (contDiffAt_const.sub ((hLam hp.1.ne').mul (by fun_prop)))).div (q.pow 2) (pow_ne_zero _ hp.2.1.ne')).mul (by fun_prop)))
 · intro p st f
   have den:0<1+p 0:=by linarith only [st.1]
   have l0:0≤actualSharpEightLambda p:=div_nonneg (sub_nonneg.mpr st.2) den.le
   have l1:actualSharpEightLambda p≤1:=(div_le_one den).mpr (by linarith only [st.1])
   have fq:actualSharpEightLambda p*p 1≤1/2:=(mul_le_mul_of_nonneg_left f l0).trans (by nlinarith only [l1])
   have u0:(1:ℝ)/4≤(1-p 1+(p 2)^2+(p 3)^2)/2:=by nlinarith only [f,sq_nonneg (p 2),sq_nonneg (p 3)]
   let u:=(1-p 1+(p 2)^2+(p 3)^2)/2
   have ur:0<u+p 0*(1-u):=by
     have h:=mul_le_mul_of_nonneg_left u0 (sub_nonneg.mpr st.2)
     change (1-p 0)*(1/4)≤(1-p 0)*u at h
     nlinarith only [h,st.1]
   exact ⟨den,by change 0<1-_;linarith only [fq],(add_pos_of_pos_of_nonneg (sq_pos_of_pos ur) (sq_nonneg _))⟩

theorem every_true_horizontal_sharp_spacetime_slot_is_the_same_smooth_eight_variable_physical_function
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(X:E→M)(z:E)(i j:Ix4)(s:ℝ):
 let x:=X z
 let k:=fun l=>mfderiv STModel STModel X z (eAxis l)
 let ξ:=H.g x (H.T x)
 let f:= -(H.g x (H.T x) (H.T x))
 let p:Y:=![s,f,Q.a x,Q.b x,Q.ψ x,H.g x (k i) (k j),ξ (k i),ξ (k j)]
 restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) z i j=actualSharpEightValue p:=by
 intro x k ξ f p
 have D:actualPhysicalD H Q.a Q.b Q.ψ s x=actualSharpEightD p:=by
   unfold actualPhysicalD actualPhysicalChi actualPhysicalErnst denominator Complex.normSq
   simp [actualSharpEightD,p,x,f,Complex.div_ofNat_re,Complex.div_ofNat_im]
   <;>ring
 change c30rGlobalSharpTensor Q s x (k i) (k j)=_
 rw [c30rGlobalSharpEval]
 unfold actualSharpEightValue c30rSharpFactor c30rGlobalL c30rRankWeight c30rOriginalF c30rSourceLambda sharpC sharpQ
 rw [D];rfl

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.actual_sharp_eight_physical_readings_are_smooth_on_their_true_positive_parameter_room
#print axioms EMClassification.C30RSeatEnds.every_true_horizontal_sharp_spacetime_slot_is_the_same_smooth_eight_variable_physical_function
