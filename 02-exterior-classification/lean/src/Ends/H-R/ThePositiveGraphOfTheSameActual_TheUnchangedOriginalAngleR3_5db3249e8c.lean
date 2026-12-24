import C30RSeatEndsTheSamePeriodicOriginalFiniteOrdinaryMarkOwnsAnExhaustiveMaterialSectionInItsInvariantProductRadiusAndActualScreenAndEveryPositiveEventIsTheTrueIntegerTranslateOfItsFixedNormalFlightR3
import C30RSeatEndsTheUniqueNormalizedClockOfTheWholeOriginalAngularTubeReadsEveryPositiveNormalPointByItsExactBalancedZeroTimeOrbitEvenWhenTheTrueOldHeightEscapesToInfinity
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge ClassificationInput
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
def materialAxisReadIntoTheBalancedPair (up:Bool)(k:ℝ)(p:Ω):Ω:=
 (if up then p.1/k else p.2/k,if up then p.2*k else p.1*k)
private theorem materialAxisReadIntoTheBalancedPair_pos (up:Bool){k:ℝ}(kp:0<k){p:Ω}(ap:0<p.1)(bp:0<p.2):
  0<(materialAxisReadIntoTheBalancedPair up k p).1 ∧ 0<(materialAxisReadIntoTheBalancedPair up k p).2:=by
  cases up
  · exact ⟨div_pos bp kp,mul_pos ap kp⟩
  · exact ⟨div_pos ap kp,mul_pos bp kp⟩
private theorem materialAxisReadIntoTheBalancedPair_prod (up:Bool){k:ℝ}(kp:0<k)(p:Ω):
    (materialAxisReadIntoTheBalancedPair up k p).1*(materialAxisReadIntoTheBalancedPair up k p).2=p.1*p.2:=by
  cases up <;> simp only [materialAxisReadIntoTheBalancedPair,Bool.false_eq_true,if_false,if_true] <;> field_simp [kp.ne'] <;> ring
/-- Exact finite-axis price for the real observer height from the same old
section. The unbounded coordinate is left in the logarithm, never
compactified; it is the actual spacetime event that has a finite limit. -/
theorem the_exhaustive_positive_material_root_at_a_finite_ordinary_mark_is_the_literal_logarithmic_height_over_the_same_balanced_reference_at_that_original_angle_and_exhausts_every_nearby_physical_section_event
    (H:ClassificationInput (M:=M) (S:=S))(S₁:Set H.outside)(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(κ T S₀ t:ℝ)(y:C)
    (D:ActualNativeGaussianFermiWriter H J κ T y)(root:ActualMaterialProductExhaustionAtAnOrdinaryFiniteMark H S₁ V J κ T S₀ t y D)
    {C₀:Type*}(P:StationaryFlow C₀)(G:Ω×C₀→M)(up:Bool)(η:ℝ)(ep:0<η)
    (k:Ω→ℝ)(kc:∀ᶠ u in 𝓝 ((chartAt Ω y) y),ContinuousAt k u)(kp:∀w,0<k w)(label:Ω→C₀)
    (each:∀n∈truePositiveNormalSquare η,∀i:C₀,let r:=Real.sqrt (n.1*n.2);let l:=Real.log (n.1/r)/κ
      0<r ∧ r<η ∧ G (n,i)=H.flow.eval l (G ((r,r),P.eval (-l) i)))
    (period:∀(m:ℕ)(i:C₀),P.eval (-(m:ℝ)*S₀) i=i)
    (read:∀ᶠ z:Ω×Ω in 𝓝 (0,(chartAt Ω y) y),0<z.1.1→0<z.1.2→
      actualArmSpacetimeRead J κ y (D.e (materialFiniteNormalPoint z.1.1 z.1.2 z.2))=G (materialAxisReadIntoTheBalancedPair up (k z.2) z.1,label z.2)):
    let u:=(chartAt Ω y) y; let x:ℝ×Ω:=(0,u)
    ∃(m:ℕ)(h:ℝ×Ω→ℝ), h x=Real.exp (κ*(t-(m:ℝ)*T)) ∧ ContDiffAt ℝ ∞ h x ∧
      let H₁:=fun z:ℝ×Ω=>h (z.1^2,z.2)
      let Z:=fun z:ℝ×Ω=>materialAxisReadIntoTheBalancedPair up (k z.2) (H₁ z,z.1^2/H₁ z)
      let τ:=fun z:ℝ×Ω=>(m:ℝ)*S₀+Real.log ((Z z).1/z.1)/κ
      let Y:=fun z:ℝ×Ω=>actualPeriodLiftedFiniteProductEvent J κ ((m:ℝ)*T) y D.e ((z.1^2,z.2),H₁ z)
      Y x=V (t,y) ∧ ContinuousAt Y x ∧
      (∀ᶠ z:ℝ×Ω in 𝓝 x,0<z.1→ContinuousAt τ z ∧
         Y z=H.flow.eval (τ z) (G ((z.1,z.1),P.eval (-(τ z)) (label z.2))) ∧
         ∃q:H.outside,q.val=Y z ∧ q∈S₁) ∧
      ∀N∈𝓝 u,∀δ>0,∀ᶠ m:M in 𝓝 (V (t,y)),∀q:H.outside,q.val=m→q∈S₁→∃r∈Ioo (0:ℝ) δ,∃i∈N,Y (r,i)=m:=by
  classical
  intro u x
  let RD:=fun z:Ω×Ω=>materialAxisReadIntoTheBalancedPair up (k z.2) z.1
  have rd(z:Ω×Ω)(q:ContinuousAt k z.2):ContinuousAt RD z:=by
    have v:ContinuousAt (fun w:Ω×Ω=>k w.2) z:=q.comp (f:=Prod.snd) continuousAt_snd
    cases up
    · exact ((continuous_snd.comp continuous_fst).continuousAt.div v (kp z.2).ne').prodMk ((continuous_fst.comp continuous_fst).continuousAt.mul v)
    · exact ((continuous_fst.comp continuous_fst).continuousAt.div v (kp z.2).ne').prodMk ((continuous_snd.comp continuous_fst).continuousAt.mul v)
  have rc:ContinuousAt RD (0,u):=rd (0,u) (Filter.Eventually.self_of_nhds kc)
  have r0:RD (0,u)=0:=by cases up <;> simp [RD,materialAxisReadIntoTheBalancedPair]
  have ch₁:∀ᶠ z:Ω×Ω in 𝓝 (0,u),(RD z).1<η:=rc.fst.eventually (gt_mem_nhds (show (RD (0,u)).1<η by rw [r0];exact ep))
  have ch₂:∀ᶠ z:Ω×Ω in 𝓝 (0,u),(RD z).2<η:=rc.snd.eventually (gt_mem_nhds (show (RD (0,u)).2<η by rw [r0];exact ep))
  let W:=fun z:Ω×Ω=>actualArmSpacetimeRead J κ y (D.e (materialFiniteNormalPoint z.1.1 z.1.2 z.2))
  let ok:=fun z:Ω×Ω=>0<z.1.1→0<z.1.2→W z=G (RD z,label z.2) ∧ RD z∈truePositiveNormalSquare η
  have germ:∀ᶠ z in 𝓝 ((0:Ω),u),ok z:=by
    filter_upwards [read,ch₁,ch₂] with z val one two
    intro a b
    obtain ⟨p,q⟩:=materialAxisReadIntoTheBalancedPair_pos up (kp z.2) a b
    exact ⟨val a b,⟨⟨p,one⟩,⟨q,two⟩⟩⟩
  let axis:=fun t:ℝ=>(((t,0):Ω),u)
  have ac:Continuous axis:=(continuous_id.prodMk continuous_const).prodMk continuous_const
  have axiszero:axis 0=((0:Ω),u):=rfl
  have aa:∀ᶠ A:ℝ in 𝓝 0,∀ᶠ z in 𝓝 (axis A),ok z:=ac.continuousAt.tendsto.eventually (axiszero.symm ▸ eventually_eventually_nhds.mpr germ)
  obtain ⟨δ,dp,all⟩:=Metric.mem_nhds_iff.mp aa
  obtain ⟨m,ap,am,h,h0,hs,Y0,cY,hreg,sign,isCut,cover⟩:=root δ dp
  let a:=Real.exp (κ*(t-(m:ℝ)*T))
  let K:=fun z:ℝ×Ω=>(z.1^2,z.2)
  have KK:Continuous K:=(continuous_fst.pow 2).prodMk continuous_snd
  have K0:K x=x:=by simp [K,x]
  have kt:Tendsto K (𝓝 x) (𝓝 x):=by simpa only [K0] using KK.tendsto x
  refine ⟨m,h,h0,hs,?_⟩
  intro H₁ Z τ Y
  have Hx:H₁ x=a:=by change h (K x)=a;rw [K0];exact h0
  have hc:ContinuousAt H₁ x:=by
    change Tendsto (h∘K) (𝓝 x) (𝓝 (h (K x)))
    rw [K0];exact hs.continuousAt.tendsto.comp kt
  let inp:=fun z:ℝ×Ω=>((H₁ z,z.1^2/H₁ z),z.2)
  have ic:ContinuousAt inp x:=(hc.prodMk ((continuous_fst.pow 2).continuousAt.div hc (Hx.symm ▸ ap.ne'))).prodMk continuousAt_snd
  have ix:inp x=axis a:=by simp [inp,x,axis,Hx,show H₁ (0,u)=a from Hx]
  have ait:Tendsto inp (𝓝 x) (𝓝 (axis a)):=ix ▸ ic.tendsto
  have oo:∀ᶠ z in 𝓝 x,ok (inp z):=ait.eventually (all (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ap];exact am))
  have ca:∀ᶠ z:ℝ×Ω in 𝓝 x,ContinuousAt h (K z):=kt.eventually <|
    ((hs.of_le (show (0:WithTop ℕ∞)≤∞ by simp)).eventually (by simp)).mono (fun _ hz=>hz.continuousAt)
  have ybase:Y x=V (t,y):=by change (fun w:ℝ×Ω=>actualPeriodLiftedFiniteProductEvent J κ ((m:ℝ)*T) y D.e (w,h w)) (K x)=_; rw [K0];exact Y0
  have yc:ContinuousAt Y x:=by
    let Yold:=fun w:ℝ×Ω=>actualPeriodLiftedFiniteProductEvent J κ ((m:ℝ)*T) y D.e (w,h w)
    have hY : ContinuousAt Yold x := cY
    change Tendsto (Yold∘K) (𝓝 x) (𝓝 (Yold (K x)))
    rw [K0];exact hY.tendsto.comp kt
  have knear:∀ᶠ z:ℝ×Ω in 𝓝 x,ContinuousAt k z.2:=(continuous_snd.tendsto x).eventually kc
  refine ⟨ybase,yc,?_,?_⟩
  · filter_upwards [oo,kt.eventually isCut,kt.eventually hreg,ca,knear] with z good cut hh smooth ckk
    intro rp
    have posH:0<H₁ z:=hh.1
    have rad:0<z.1^2:=sq_pos_of_pos rp
    have bp:0<z.1^2/H₁ z:=div_pos rad posH
    obtain ⟨real,inside⟩:=good posH bp
    obtain ⟨_,fly,q,qval,qcut⟩:=cut rad
    obtain ⟨_,_,actual⟩:=each (Z z) inside (label z.2)
    have pr:(Z z).1*(Z z).2=z.1^2:=(materialAxisReadIntoTheBalancedPair_prod up (kp z.2) (H₁ z,z.1^2/H₁ z)).trans (by field_simp [posH.ne'])
    have sqrt:Real.sqrt ((Z z).1*(Z z).2)=z.1:=by rw [pr,Real.sqrt_sq rp.le]
    let t':=Real.log ((Z z).1/z.1)/κ
    change G (Z z,label z.2)=H.flow.eval _ (G ((_,_),P.eval _ (label z.2))) at actual
    rw [sqrt] at actual
    have combo:P.eval (-(τ z)) (label z.2)=P.eval (-t') (label z.2):=by
      change P.eval (-((m:ℝ)*S₀+t')) _=_
      rw [show -((m:ℝ)*S₀+t')= -t'+ (-(m:ℝ)*S₀) by ring,P.add,period]
    have cc:ContinuousAt H₁ z:=smooth.comp (f:=K) KK.continuousAt
    have cinput:ContinuousAt inp z:=(cc.prodMk ((continuous_fst.pow 2).continuousAt.div cc posH.ne')).prodMk continuousAt_snd
    have zz:ContinuousAt Z z:=(rd (inp z) ckk).comp (f:=inp) cinput
    have zpos:0<(Z z).1:=inside.1.1
    have tim:ContinuousAt τ z:=continuousAt_const.add <| ((continuousAt_fst.comp (f:=Z) zz).div continuousAt_fst rp.ne').log (div_pos zpos rp).ne' |>.div_const κ
    refine ⟨tim,?_,q,qval,qcut⟩
    change Y z=H.flow.eval ((m:ℝ)*S₀) (W (inp z)) at fly
    rw [fly,real,actual,combo]
    exact (H.flow.add ((m:ℝ)*S₀) t' _).symm
  · intro N ns d dpos
    filter_upwards [cover N ns (d^2) (sq_pos_of_pos dpos)] with p meeting
    intro q hq qcut
    obtain ⟨s,hs',i,hi,ev⟩:=meeting q hq qcut
    let r:=Real.sqrt s
    have rpos:0<r:=Real.sqrt_pos.mpr hs'.1
    have rs:r^2=s:=Real.sq_sqrt hs'.1.le
    have rd:r<d:=by nlinarith [hs'.2]
    refine ⟨r,⟨rpos,rd⟩,i,hi,?_⟩
    change actualPeriodLiftedFiniteProductEvent J κ ((m:ℝ)*T) y D.e ((r^2,i),h (r^2,i))=p
    rw [rs];exact ev
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_exhaustive_positive_material_root_at_a_finite_ordinary_mark_is_the_literal_logarithmic_height_over_the_same_balanced_reference_at_that_original_angle_and_exhausts_every_nearby_physical_section_event
