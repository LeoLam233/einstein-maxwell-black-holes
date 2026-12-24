import C30RTod5TheSameActualRetainedExtremeRootIsSpacelikeInTheOriginalSharpTensorBeforeChoosingItsCorotatingHeightR6
import C30RTod5TheActualSharpMaximalGraphOnItsRetainedOpenDepthWindowHasOneSmoothWholeAngleFixedAlphaRechartWithoutExtendingTheFillingR2

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (RModel.prod I₂)
variable {M S D C:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace D][T2Space D][ChartedSpace V D][IsManifold CutModel ∞ D]
  [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C][CompactSpace C][PreconnectedSpace C][Nonempty C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- Recut the original retained section of one already solved compact
sharp problem. The physical spacelikeness is a consequence of its own
true pressure and native equation; the unchanged material time line comes
from the original charged Gaussian. All angles share the same smooth
height on the whole open radial interval. -/
theorem c30rTod5_the_retained_original_extreme_part_of_the_actual_normalized_compact_zero_has_its_own_smooth_whole_angle_fixed_alpha_roof_and_keeps_its_power_height
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P₀:OpenPartialHomeomorph Q D)(s:ℝ)(base:D)(u:D→ᵇℝ)
    (solved:C30RTod5ActualNormalizedSharpZero F base s u)
    (inv:∀p,ContMDiffOn 𝓘(ℝ,V) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,
      chartB ((F.nativeSharp s).metricAt 0 p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))
    (T:M→ℝ)(time:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (e:OpenPartialHomeomorph Q (ℝ×C))(b l η δ G₀:ℝ)(bd:Real.exp (-b)≤δ)
    (lb:l≤b)(Bpos:0≤b)(Gpos:0<G₀)(cut:δ*G₀≤η)
    (up:Bool)(J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(P:StationaryFlow C)
    (W:∀y:C,TangentSpace I₂ y)
    (ps:ContMDiff I₃ I₂ ∞ (fun u:ℝ×C=>P.eval u.1 u.2))
    (φs:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (φ0:∀y,Φ (y,0)=y)(φa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (flowW:∀y,IsMIntegralCurve (fun t=>Φ (y,t)) W)
    (γ:∀y,0<Γ y ∧ Γ y≤G₀)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (depth:Set ℝ)(depthOpen:IsOpen depth)(deep:depth⊆Ioi b)
    (tar:depth×ˢ(univ:Set C)⊆e.target)(retained:e.symm '' (depth×ˢ(univ:Set C))⊆P₀.source)
    (B:ℝ)(B0:0≤B):
    letI:=H.actualOrbitChartedSpace
    let σ:=orientedStationaryTime up 1
    let U:=fun p:Q=>u (P₀ p)
    let r:=fun d:ℝ=>Real.exp (-d)
    let f:=fun z:ℝ×C=>σ*U (e.symm z)
    (∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,
      H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))→
    (∀s>l,∀y,(N.product (0,e.symm (s,y))).val=J (Γ y*r s) (-Real.exp s,Φ (y,s)))→
    (∀r∈Ioo (0:ℝ) δ,∀t:ℝ,∀y:C,∃ i:C,y∈(chartAt Ω i).source ∧
      let q:=originalChargedNativePhaseVector (t,r,(chartAt Ω i) y)
      let X:=originalChargedScaledCorotatingEvent J i Γ Φ 1
      let w:=mfderiv I₂ I₂ (chartAt Ω i) y (W y)
      let v:=mfderiv NativeSpaceTimeModel STModel X q (originalSharpExtremeTimeMinusDriftTangent r w)
      c30rGlobalSharpTensor Qe s (X q) v v<0)→
    ContMDiffOn I₃ CutModel ∞ e.symm e.target→
    (∀p y,p∈P₀.source→y∈P₀.source→y∈(extChartAt CutModel p).source→
      let a:=extChartAt CutModel p
      P₀ y∈(A.chart (P₀ p)).source ∧ A.chart (P₀ p) (P₀ y)=a y ∧ ∀t:ℝ,
        (F.nativeSharp s).metricAt 0 (P₀ p) (actualAxisRepack.symm (t,a y))=
          c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,a y)))→
    (∀d∈depth,∀y:C,|U (e.symm (d,y))|≤B+17*(r d)^(-(1/2:ℝ)))→
    ∃h:ℝ×C→ℝ,ContMDiffOn I₃ RModel ∞ h (depth×ˢ(univ:Set C)) ∧
      EqOn (h∘(fun z:ℝ×C=>(z.1,Φ (P.eval (f z) z.2,r z.1*f z)))) f (depth×ˢ(univ:Set C)) ∧
      (∀d∈depth,∀α:C,h (d,α)=σ*U (e.symm (d,P.eval (-h (d,α)) (Φ (α,-(r d*h (d,α))))))) ∧
      ∀d∈depth,∀α:C,|h (d,α)|≤B+17*(r d)^(-(1/2:ℝ)):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro σ U r f flight zeroEvt field es mapped height
  have sig(t:ℝ):orientedStationaryTime up t=σ*t:=by cases up <;> simp [σ,orientedStationaryTime]
  have zero:∀d>b,∀y:C,
      let p:=J (Γ y*r d) (-Real.exp d,Φ (y,d))
      ∃h:p∈H.outside,e.symm (d,y)=H.actualOrbitProjection ⟨p,h⟩ ∧ T p=0:=by
    intro d dd y p
    let x:=N.product (0,e.symm (d,y))
    have xp:x.val=p:=zeroEvt d (lb.trans_lt dd) y
    refine ⟨xp ▸ x.property,?_⟩
    have rx:(⟨p,xp ▸ x.property⟩:H.actualOutsideOpen)=x:=Subtype.ext xp.symm
    have e₀:=time (⟨p,xp ▸ x.property⟩:H.actualOutsideOpen)
    rw [rx] at e₀
    have eq:(0,e.symm (d,y))=(T x.val,H.actualOrbitProjection x):=(N.product.symm_apply_apply _).symm.trans e₀
    refine ⟨?_,?_⟩
    · rw [rx]
      exact congrArg Prod.snd eq
    · rw [←xp]
      exact (congrArg Prod.fst eq).symm
  let G:=fun (ρ t:ℝ)(y:C)=>let a:=Φ (y,-Real.log ρ); J (Γ a*ρ) (t-1/ρ,a)
  have flowG:∀ρ∈Ioo (0:ℝ) δ,∀t v θ,G ρ (t+orientedStationaryTime up v) (P.eval (orientedStationaryTime up v) θ)=
      H.flow.eval v (G ρ t θ):=by
    intro ρ rr t v θ
    let a:=Φ (θ,-Real.log ρ)
    have gg:Γ a*ρ∈Ioo (0:ℝ) η:=by
      exact ⟨mul_pos (γ a).1 rr.1,((mul_le_mul_of_nonneg_right (γ a).2 rr.1.le).trans_lt
        (mul_lt_mul_of_pos_left rr.2 Gpos)).trans_le (by simpa only [mul_comm] using cut)⟩
    have move:Φ (P.eval (orientedStationaryTime up v) θ,-Real.log ρ)=P.eval (σ*v) a:=by
      rw [sig,comm]
    change J (Γ (Φ (P.eval (orientedStationaryTime up v) θ,-Real.log ρ))*ρ)
      (t+orientedStationaryTime up v-1/ρ,Φ (P.eval (orientedStationaryTime up v) θ,-Real.log ρ))=
      H.flow.eval v (J (Γ a*ρ) (t-1/ρ,a))
    rw [move,invP,sig,flight (Γ a*ρ) gg (t-1/ρ,a) v]
    have k:t+σ*v-1/ρ=t-1/ρ+σ*v:=by ring
    rw [k]
  obtain ⟨us,span⟩:=
    c30rTod5_the_same_native_filled_root_pays_its_actual_retained_original_sharp_spacelike_tangent_and_smooth_height_before_corotation
      N Qe A F P₀ s base u solved inv lor mapped
  have size(z:ℝ×C)(hz:z∈depth×ˢ(univ:Set C)):|r z.1*U (e.symm z)|≤B+17:=by
    have rp:0<r z.1:=Real.exp_pos _
    have ra:r z.1≤1:=by
      simpa only [r,Real.exp_zero] using
        (Real.exp_le_exp.mpr (show -z.1≤0 from neg_nonpos.mpr (Bpos.trans ((deep hz.1).le))))
    have rpow:r z.1*(r z.1)^(-(1/2:ℝ))=(r z.1)^(1/2:ℝ):=by
      calc
        _=(r z.1)^(1:ℝ)*(r z.1)^(-(1/2:ℝ)):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add rp];norm_num
    have root:(r z.1)^(1/2:ℝ)≤1:=by
      rw [←Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt ra).trans_eq Real.sqrt_one
    rw [abs_mul,abs_of_pos rp]
    calc
      _≤r z.1*(B+17*(r z.1)^(-(1/2:ℝ))):=mul_le_mul_of_nonneg_left (height z.1 hz.1 z.2) rp.le
      _=B*r z.1+17*(r z.1)^(1/2:ℝ):=by rw [mul_add,mul_left_comm (r z.1) 17,rpow,mul_comm (r z.1) B]
      _≤B+17:=by nlinarith only [mul_le_mul_of_nonneg_left ra B0,root]
  obtain ⟨h,hs,_,same,back⟩:=
    c30rTod5_the_actual_late_compact_sharp_section_has_its_own_unchanged_fixed_alpha_recut_on_each_retained_open_depth_window
      N (c30rGlobalSharpTensor Qe s) T time e b δ bd up P.eval J Γ Φ W ps φs P.zero P.add φ0 φa flowW invΦ
      zero depth depthOpen deep tar P₀.source P₀.open_source retained field U (B+17) (by linarith only [B0])
      flowG es us size (fun z hz w=>span (e.symm z) (retained ⟨z,hz,rfl⟩) w)
  have read(d:ℝ)(dd:d∈depth)(α:C):
      h (d,α)=σ*U (e.symm (d,P.eval (-h (d,α)) (Φ (α,-(r d*h (d,α)))))):=by
    exact (back (show (d,α)∈depth×ˢ(univ:Set C) from ⟨dd,mem_univ α⟩)).symm
  refine ⟨h,hs,same,read,?_⟩
  intro d dd α
  rw [read d dd α,abs_mul,show |σ|=1 by cases up <;> norm_num [σ,orientedStationaryTime],one_mul]
  exact height d dd _

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_retained_original_extreme_part_of_the_actual_normalized_compact_zero_has_its_own_smooth_whole_angle_fixed_alpha_roof_and_keeps_its_power_height
