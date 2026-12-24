import C30RSeatHorizontalElectrovacDivergence
import integration_tod3.StationaryActualCoordinateRicci
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



theorem c30rRicciOfTrueSlotGerm (G A:Cov2) (x:SpaceTimeModel) (e:G=ᶠ[𝓝 x]A) (i j:Ix4):ricci G x i j=ricci A x i j := by
  have chr(y:SpaceTimeModel)(eq:G=ᶠ[𝓝 y]A)(a b c:Ix4):christoffel G y a b c=christoffel A y a b c:=by
    have d(i j k:Ix4):chartPartial (fun z=>G z i j) y k=chartPartial (fun z=>A z i j) y k:=by
      have o:(fun z=>G z i j)=ᶠ[𝓝 y](fun z=>A z i j):=eq.mono (fun _ t=>congrArg (fun B:R4=>B i j) t)
      exact DFunLike.congr_fun o.fderiv_eq _
    simp only [christoffel,eq.self_of_nhds,d]
  have de(a b c d:Ix4):chartPartial (fun y=>christoffel G y a b c) x d=chartPartial (fun y=>christoffel A y a b c) x d:=by
    have s:(fun y=>christoffel G y a b c)=ᶠ[𝓝 x](fun y=>christoffel A y a b c):=(eventually_eventually_nhds.mpr e).mono (fun y t=>chr y t a b c)
    exact DFunLike.congr_fun s.fderiv_eq _
  simp only [ricci,de,chr x e]

/-- Re-reading the Ricci form consumes the two-jet germ of the
genuine physical rank metric, not only an equality of its value. -/
theorem c30rSamePhysicalRegisterHasSmoothNonsingularMetricRoom {q:H.outside} (W:ActualAffinePhysicalBox H q)
    (Q:ActualNormalizedErnstPotentials H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (l:SpaceTimeModel→V4)
    (orient:W.c30rPositive Q) (good:W.c30rPrimitive Q s l):
    let t:=Real.arccos s
    let d:=registeredAngleD (W.c30rU Q) t
    let P:=W.c30rMetric Q l t
    let Ω:=W.dom∩{y|d y≠0}
    IsOpen Ω ∧ (∀i j,ContDiffOn ℝ ∞ (fun y=>P y i j) Ω) ∧ (∀y,(P y).transpose=P y) ∧
      (∀y∈Ω,IsUnit (P y).det) ∧
      ∀y∈Ω,∀i j,ricci P y i j=2*(emStress P (readRealTwo (W.c30rFirst Q l t)) y i j+emStress P (readRealTwo (W.c30rSecond Q l t)) y i j) := by
  intro t d P Ω
  have room:=W.produces_originalRotationChart Q.o orient Q.a Q.b Q.ψ Q.aDeriv Q.bDeriv Q.twistDeriv Q.aFlow Q.bFlow Q.twistFlow
  have us:=actual_originalU_smooth_on W.dom _ room.ernst.ernstSmooth
  have ds(y:SpaceTimeModel)(hy:y∈W.dom):ContDiffAt ℝ ∞ d y:=by
    have chi:=actual_chi_angle_contDiffAt (W.c30rU Q) t y ∞ ((us y hy).contDiffAt (W.dom_open.mem_nhds hy))
    have r:=Complex.reCLM.contDiff.contDiffAt.comp y chi
    have i:=Complex.imCLM.contDiff.contDiffAt.comp y chi
    exact (r.mul r).add (i.mul i)
  have op:IsOpen Ω:=by
    apply isOpen_iff_mem_nhds.mpr;intro y hy
    exact inter_mem (W.dom_open.mem_nhds hy.1) ((ds y hy.1).continuousAt.eventually_ne hy.2)
  have wn(x:SpaceTimeModel)(hx:x∈W.dom):l x 0=1-(registeredAngleDenPoly (W.c30rU Q)).eval x s:=by
    rw [actual_registered_den_poly_eval,W.c30rPhysicalChi_read Q s x hx];exact good.2.1 x hx
  obtain ⟨_,_,_,_,_,field⟩:=actual_classification_c30r_local_action W.dom W.metric
    (W.originalErnst Q.a Q.b Q.ψ) (W.originalPhi Q.a Q.b) W.originalMaxwell (W.originalCorrected Q.a Q.b)
    room (W.originalPhi_stationary Q.a Q.b Q.aFlow Q.bFlow) W.originalMaxwell_stationary s hs.1 hs.2 l good.1 wn good.2.2
  have real(y:SpaceTimeModel)(hy:y∈Ω):ActualRotationAt W.metric (W.originalErnst Q.a Q.b Q.ψ) (W.originalPhi Q.a Q.b) W.originalMaxwell
      (W.originalCorrected Q.a Q.b) (fun _=>l) t y:=by
    obtain ⟨_,v⟩:=field y hy.1 (fun zero=>hy.2 (by
      change Complex.normSq (denominator (W.c30rU Q y) ((Real.cos (Real.arccos s):ℝ):ℂ))=0
      rw [Real.cos_arccos (by linarith only [hs.1]) hs.2];change Complex.normSq (registeredChiParameter (W.c30rU Q) y s)=0;rw [zero,map_zero]))
    exact v
  refine ⟨op,?_,fun y=>c30rGaugeRankSym _ _ _ (room.gSymm y),fun y hy=>isUnit_iff_ne_zero.mpr (real y hy).1.1.ne,fun y hy=>(real y hy).1.2.1⟩
  intro i j y hy
  let B:=fun x=>actualRankA stationTime (l x) (d x)
  have b(a c:Ix4):ContDiffAt ℝ ∞ (fun x=>B x a c) y:=by
    simp only [B,actualRankA,rankTerm_slot,Matrix.add_apply]
    exact contDiffAt_const.add (contDiffAt_const.mul (((good.1 c).contDiffAt (W.dom_open.mem_nhds hy.1)).div (ds y hy.1) hy.2))
  have bg(a c:Ix4):ContDiffAt ℝ ∞ (fun x=>((B x).transpose*W.metric x) a c) y:=by
    simp_rw [Matrix.mul_apply,Matrix.transpose_apply];exact ContDiffAt.sum (fun k _=>(b k a).mul ((room.gSmooth k c).contDiffAt (W.dom_open.mem_nhds hy.1)))
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ∞ (fun x=>d x*(((B x).transpose*W.metric x)*B x) i j) y
  apply (ds y hy.1).mul;simp_rw [Matrix.mul_apply];exact ContDiffAt.sum (fun k _=>(bg i k).mul (b k j))

#print axioms c30rSamePhysicalRegisterHasSmoothNonsingularMetricRoom
end
end EMClassification.Tod4

