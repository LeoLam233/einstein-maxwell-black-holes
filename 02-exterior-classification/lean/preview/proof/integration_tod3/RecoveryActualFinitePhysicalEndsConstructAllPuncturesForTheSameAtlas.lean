import integration_tod3.RecoveryActualOriginalCylindricalMetricBoundsPayAllDevelopingSpeeds
import integration_tod3.RecoveryActualSameCylinderSpeedConstructsPuncturesInDevelopedSpace
import integration_tod3.RecoveryActualTrueFlatPuncturesGiveThePublishedMPCentersAndScalar

/-! One real end book before any spin limit, development or model is
selected. Its inner bounds refer only to physical h-length and the
original lapse. The finite cover proof produces each center, its
uniform trace, injectivity and the global homeomorphism. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Topology SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000

variable {B Ω:Type*} [TopologicalSpace B] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω] {k:ℕ}

structure ActualRecoveryOriginalCylinderEnds (A:ActualSpatialMetricAtlas B) (N:B→ℝ) (outer:SpaceModel→B) (R₀:ℝ) (k:ℕ)
    (Ω:Type*) [TopologicalSpace Ω] where
  cylinder : Fin k→ℝ×Ω→B
  height : Fin k→B→ℝ
  start : Fin k→ℝ
  cont : ∀i,ContinuousOn (cylinder i) (Ici (start i) ×ˢ (univ:Set Ω))
  ht : ∀i s,s≥start i→∀z,height i (cylinder i (s,z))=s
  tailOpen : ∀i s,s≥start i→IsOpen (actualRecoveryTail (cylinder i) s)
  sideOpen : ∀i s,s≥start i→IsOpen (actualRecoveryTail (cylinder i) s ∪ actualRecoveryTransverseCut (cylinder i) s)ᶜ
  separate : ∀i j,i≠j→∀s t,s≥start i→t≥start j→Disjoint (actualRecoveryTail (cylinder i) s) (actualRecoveryTail (cylinder j) t)
  compactCore : ∀T:ℝ,R₀≤T→∀n:ℕ,IsCompact ((⋃i,actualRecoveryTail (cylinder i) (start i+(n:ℝ)))∪actualWrittenOuterTail outer T n)ᶜ
  baseAngle : Fin k→Ω
  lapsePrice : Fin k→ℝ
  radialSpeed : Fin k→ℝ
  angleSpeed : Fin k→ℝ
  exponent : Fin k→ℝ
  lapsePrice_nonnegative : ∀i,0≤lapsePrice i
  radialSpeed_nonnegative : ∀i,0≤radialSpeed i
  angleSpeed_nonnegative : ∀i,0≤angleSpeed i
  exponent_positive : ∀i,0<exponent i
  lapse : ∀i s,s≥start i→∀z,N (cylinder i (s,z))≤lapsePrice i*Real.exp ((-exponent i)*s)
  radialPath : ∀i s,s≥start i→actualRecoveryOriginalMetricPathSpeedAt A (fun t=>cylinder i (t,baseAngle i)) s (radialSpeed i)
  angularPaths : ∀i s,s≥start i→∀z,∃g:ℝ→B,g 0=cylinder i (s,baseAngle i) ∧ g 1=cylinder i (s,z) ∧
    ∀t∈Icc (0:ℝ) 1,(∃w,g t=cylinder i (s,w)) ∧ actualRecoveryOriginalMetricPathSpeedAt A g t (angleSpeed i)
  grows : ∀D:ℝ,∃S,∀y,S≤‖y‖→D<N (outer y)

variable [T2Space B]

omit [CompactSpace Ω] [Nonempty Ω] [T2Space B] in
theorem ActualRecoveryOriginalCylinderEnds.original_lapse_vanishes_on_every_inner
    {A:ActualSpatialMetricAtlas B} {N:B→ℝ} {outer:SpaceModel→B} {R₀:ℝ}
    (E:ActualRecoveryOriginalCylinderEnds A N outer R₀ k Ω) (i:Fin k) (ε:ℝ) (ep:0<ε) :
    ∃S,∀s≥S,∀z,N (E.cylinder i (s,z))<ε := by
  have T : Tendsto (fun s:ℝ=>E.exponent i*s) atTop atTop := tendsto_id.const_mul_atTop (E.exponent_positive i)
  have V : Tendsto (fun s:ℝ=>E.lapsePrice i*Real.exp ((-E.exponent i)*s)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,neg_mul,mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp T).const_mul (E.lapsePrice i)
  obtain ⟨S,far⟩:=eventually_atTop.mp (V.eventually (Iio_mem_nhds ep))
  exact ⟨max S (E.start i),fun s hs z=>(E.lapse i s ((le_max_right _ _).trans hs) z).trans_lt
    (far s ((le_max_left _ _).trans hs))⟩

theorem ActualRecoveryOriginalCylinderEnds.original_metric_produces_its_complete_punctured_development
    {A:ActualSpatialMetricAtlas B} {N:B→ℝ} {outer:SpaceModel→B} {R₀:ℝ}
    (E:ActualRecoveryOriginalCylinderEnds A N outer R₀ k Ω)
    (np:∀q,0<N q) (Y:B→SpaceModel) (Yl:IsLocalHomeomorph Y)
    (reg:∀p z,z∈(A.chart p).target→ContDiffAt ℝ ∞ (Y ∘ (A.chart p).symm) z ∧
       (actualNativeSpatialJacobian (Y ∘ (A.chart p).symm) z).transpose*actualNativeSpatialJacobian (Y ∘ (A.chart p).symm) z=
        (N ((A.chart p).symm z))^2 • A.metric p z)
    (O:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (R L:ℝ) (RR:R₀≤R) (L0:0≤L)
    (far:∀x,R<‖x‖→DifferentiableAt ℝ (Y ∘ outer) x ∧ ‖Y (outer x)-O x‖≤L ∧
      ‖fderiv ℝ (Y ∘ outer) x-O.toContinuousLinearEquiv.toContinuousLinearMap‖≤(1/2:ℝ)) :
    ∃P:Fin k→SpaceModel,Injective P ∧
      (∀i V,V∈𝓝 (P i)→∃S,∀s≥S,∀z,Y (E.cylinder i (s,z))∈V) ∧
      ∃F:B≃ₜEndAvoid P,∀q,(F q).val=Y q := by
  classical
  choose P _ lim using fun i=>actual_recovery_original_cylinder_metric_delivers_same_uniform_point A N np Y reg
    (fun s z=>E.cylinder i (s,z)) (E.baseAngle i) (E.start i) (E.lapsePrice i) (E.radialSpeed i)
    (E.angleSpeed i) (E.exponent i) (E.lapsePrice_nonnegative i) (E.radialSpeed_nonnegative i) (E.angleSpeed_nonnegative i)
    (E.exponent_positive i) (E.lapse i) (E.radialPath i) (E.angularPaths i)
  let T:=fun i (n:ℕ)=>actualRecoveryTail (E.cylinder i) (E.start i+(n:ℝ))
  have anti (i:Fin k) : Antitone (T i) := by
    intro n m h q
    rintro ⟨⟨t,z⟩,⟨hp,_⟩,rfl⟩
    refine ⟨(t,z),⟨?_,trivial⟩,rfl⟩
    have hn:(n:ℝ)≤m:=Nat.cast_le.mpr h
    change E.start i+(n:ℝ)<t
    linarith only [hn,show E.start i+(m:ℝ)<t from hp]
  have discrete (i:Fin k) (V:Set SpaceModel) (hv:V∈𝓝 (P i)) : ∃n,∀q∈T i n,Y q∈V := by
    obtain ⟨s,_,hs⟩:=lim i V hv
    obtain ⟨n,hn⟩:=exists_nat_gt (s-E.start i)
    refine ⟨n,?_⟩
    rintro _ ⟨⟨t,z⟩,⟨ht,_⟩,rfl⟩
    exact hs t (by linarith only [hn,show E.start i+(n:ℝ)<t from ht]) z
  have continuousLimit (i:Fin k) (V:Set SpaceModel) (hv:V∈𝓝 (P i)) :
      ∃S,∀s≥S,∀z,Y (E.cylinder i (s,z))∈V := by obtain ⟨s,_,hs⟩:=lim i V hv;exact ⟨s,hs⟩
  obtain ⟨Q,rQ⟩:=actual_recovery_cut_homeomorph_from_real_ends Y Yl P T anti discrete outer O R L L0 (E.compactCore R RR)
    (fun x hx=>(far x hx).2.1) (fun x hx=>(far x hx).1) (fun x hx=>(far x hx).2.2)
  obtain ⟨inj,F,r⟩:=actual_recovery_development_cylinder_global Y Yl P Q rQ E.cylinder E.height E.start
    E.cont E.ht E.tailOpen E.sideOpen E.separate continuousLimit
  exact ⟨P,inj,continuousLimit,F,r⟩

#print axioms ActualRecoveryOriginalCylinderEnds.original_lapse_vanishes_on_every_inner
#print axioms ActualRecoveryOriginalCylinderEnds.original_metric_produces_its_complete_punctured_development
end
end EMClassification.Tod3.Recovery