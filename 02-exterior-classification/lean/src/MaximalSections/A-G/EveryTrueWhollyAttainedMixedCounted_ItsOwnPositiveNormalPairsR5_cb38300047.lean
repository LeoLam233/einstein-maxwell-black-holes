import C30RTod5TwoActualNormalObserversOfTheSameWhollyAttainedMarkPayOneContinuousPhysicalLogRecutCorrectionR3
import C30RTod5TheSameBalancedMixedEndHasAnActualWholeAffineClockReadingEveryPhysicalPositiveNormalPairAndItsExactOrbitDepthR2
import C30RSeatEndsTheSameFullyReachedCountedTubeKeepsTheJointOriginalAngularKillingTimeAndThePhysicalPointMapInItsOwnBalancedSmoothAtlas
import C30RSeatEndsTheOriginalZeroTimeReferenceOfTheSameWhollyAttainedCountedEndOwnsItsCompleteBalancedNormalOrbitOnEveryActualProductRadiusR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology
open ClassificationInput WedgeEdge Tod4
open scoped Topology Manifold ContDiff Interval
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- At one wholly attained original mixed component, take just one
actual positive normal observer and its true finite-period gauge.
All spacetime normal reads and every stationary return use this same
writer and the untouched old counted reference. The old reference
can have a variable angular time correction; its continuity already
suffices for the whole actual normalized clock on all deep orbits. -/
theorem c30rTod5_the_same_wholly_attained_positive_period_pays_the_whole_affine_log_clock_and_its_angular_bundle_with_the_actual_continuous_old_phase
    {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H) (x:SpaceModel) (xR:H.R<‖x‖)
    (c:edgeComponents R.sectionSet) (φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface)
    (emb:IsOpenEmbedding φ) (kc:IsCompact (range φ)) (kn:IsConnected (range φ))
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (D:PhysicalReferenceForOneOriginalMark R c)(reg:OriginalAttainedMarkedPhysicalCountingSource R c φ B D)
    (T:ℝ) (Tp:0<T) (period:∀y,D.P.eval T y=y)
    (cont:∀y:↥c.val,Continuous (fun s:ℝ=>D.P.eval s y))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (b:ℝ) (bp:0<b) (ba:b<D.a)
    (tar:e.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val))
    (read:∀s,-Real.log b<s→∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-s)∧e.symm (s,y)=D.b (r,y)) :
    let X:=H.originalPhysicalSeparatedDoubleSurface
    ∃ ch:ChartedSpace (ℝ×ℝ) X,letI : ChartedSpace (ℝ×ℝ) X:=ch
    ∃ (h w:X→ℝ) (κ:ℝ) (t ρ:M→ℝ) (η:ℝ) (l:↥c.val→ℝ),
      let I:=𝓘(ℝ,ℝ×ℝ)
      let G:=actualWhollyAttainedNormalizedCornerEvent B h w
      let K:TopologicalSpace.Opens X:=⟨range φ,emb.isOpen_range⟩
      let q:=fun m:↥K=>m.val.val.point
      let k:=fun m:↥K=>Real.exp (-w m.val) • (B m.val).gaugedOutgoing (h m.val)
      let n:=fun m:↥K=>Real.exp (w m.val) • (B m.val).gaugedIncoming (h m.val)
      let Y:=fun z:(ℝ×ℝ)×↥K=>H.actualExpBase (originalCornerNormalPhase q k n z.2 z.1.1 z.1.2)
      IsManifold I ∞ X ∧ ContMDiff I STModel ∞ (fun m:X=>m.val.point) ∧
      ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×X=>H.originalDoubleKillingLabel z.1 z.2) ∧
      (∀y,0<h y) ∧ 0<κ ∧ 0<η ∧ η≤b ∧
      (∀y∈range φ,ContMDiffAt I RModel ∞ w y) ∧
      (∀ p∈H.outside,∀s,t (H.flow.eval s p)=s+t p ∧ ρ (H.flow.eval s p)=ρ p) ∧
      (∀ p:H.actualOutsideOpen,ρ p.val=Real.exp (-(e (H.actualOrbitProjection p)).1)) ∧
      (∀ A B':ℝ,0<A→0<B'→Real.sqrt (A*B')<η→∀y:↥c.val,
        G (φ y) A B'∈H.outside ∧ ρ (G (φ y) A B')=Real.sqrt (A*B') ∧
        t (G (φ y) A B')=(Real.log A-Real.log B')/(2*κ)) ∧
      (∀ s y A B', G (φ y) A B'∈H.outside→
        H.flow.eval s (G (φ y) A B')=G (φ (D.P.eval s y)) (Real.exp (κ*s)*A) (Real.exp (-(κ*s))*B')) ∧
      (∀ u v y,Y ((u,v),⟨φ y,mem_range_self y⟩)=G (φ y) u v) ∧
      (∀ m:↥K,
        (∀ᶠ z:(ℝ×ℝ)×↥K in 𝓝 (0,m),∃E:OpenPartialHomeomorph ((ℝ×ℝ)×↥K) M,
          z∈E.source ∧ Y=ᶠ[𝓝 z]E ∧ ContMDiffAt (I.prod I) STModel ∞ Y z ∧ ContMDiffAt STModel (I.prod I) ∞ E.symm (Y z)) ∧
        Y (0,m)=q m ∧
        (∀u v:ℝ×ℝ,(show SpaceTimeModel from mfderiv (I.prod I) STModel Y (0,m) (u,v))=
          u.1 • k m+u.2 • n m+(show SpaceTimeModel from mfderiv I STModel q m v)) ∧
        H.g (q m) (k m) (k m)=0 ∧ H.g (q m) (n m) (n m)=0 ∧ H.g (q m) (k m) (n m)=1/2 ∧
        FutureCausal H.g H.timeDirection (q m) (k m) ∧ FutureCausal H.g H.timeDirection (q m) (-(n m)) ∧
        ∀v:ℝ×ℝ,let u:SpaceTimeModel:=mfderiv I STModel q m v
          H.g (q m) (k m) u=0 ∧ H.g (q m) (n m) u=0 ∧ (v≠0→0<H.g (q m) u u)) ∧
      Continuous l ∧
      (∀ (r:↥(Ioo (0:ℝ) D.a))(y:↥c.val),∃j:H.actualOutsideOpen,
        D.b (r,y)=H.actualOrbitProjection j ∧ ∀s:ℝ,
          G (φ (D.P.eval (s-l y/κ) y)) (r.val*Real.exp (κ*s)) (r.val*Real.exp (-(κ*s)))=
            H.flow.eval (s-l y/κ) j.val) ∧
      ∀ p:H.actualOutsideOpen,H.actualOrbitProjection p∈e.source→
        Real.exp (-(e (H.actualOrbitProjection p)).1)<η→
        ∃ (r s:ℝ)(y:↥c.val),r=Real.exp (-(e (H.actualOrbitProjection p)).1)∧0<r∧r<η∧
          p.val=G (φ y) (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) := by
  classical
  intro X
  let K:TopologicalSpace.Opens X:=⟨range φ,emb.isOpen_range⟩
  let I:=𝓘(ℝ,ℝ×ℝ)
  obtain ⟨ch,h,a,man,qs,ps,hp,ap,kp,measures,gain,axes,positive,moves⟩ :=
    the_actual_balanced_fully_attained_tube_keeps_its_original_smooth_joint_angular_time_and_point_map_together_with_the_four_normal_and_screen_legs
      R x xR c φ emb kc kn B D reg T Tp period
  letI : ChartedSpace (ℝ×ℝ) X:=ch
  let κ:=Real.log a/T
  let w:=fun m:X=>(∫s in (0:ℝ)..T,Real.log (theGenuineMarkedMiddleGain B h s m))/T
  let G:=actualWhollyAttainedNormalizedCornerEvent B h w
  let q:=fun m:↥K=>m.val.val.point
  let k:=fun m:↥K=>Real.exp (-w m.val) • (B m.val).gaugedOutgoing (h m.val)
  let n:=fun m:↥K=>Real.exp (w m.val) • (B m.val).gaugedIncoming (h m.val)
  let Y:=fun z:(ℝ×ℝ)×↥K=>H.actualExpBase (originalCornerNormalPhase q k n z.2 z.1.1 z.1.2)
  have showSame(u v:ℝ)(y:↥c.val):Y ((u,v),⟨φ y,mem_range_self y⟩)=G (φ y) u v := by
    unfold Y G actualWhollyAttainedNormalizedCornerEvent originalCornerNormalPhase k n q
    rw [smul_smul,smul_smul]
  have mov(s:ℝ)(y:↥c.val)(A B':ℝ)(X₀:G (φ y) A B'∈H.outside) :
      H.flow.eval s (G (φ y) A B')=G (φ (D.P.eval s y)) (Real.exp (κ*s)*A) (Real.exp (-(κ*s))*B') := by
    have V:=moves s y A B' (show Y ((A,B'),⟨φ y,mem_range_self y⟩)∈H.outside from (showSame A B' y).symm ▸ X₀)
    change H.flow.eval s (Y ((A,B'),⟨φ y,mem_range_self y⟩))=
      Y ((Real.exp (κ*s)*A,Real.exp (-(κ*s))*B'),⟨φ (D.P.eval s y),mem_range_self _⟩) at V
    rw [showSame,showSame] at V
    exact V
  have wc : Continuous (fun y:↥c.val=>w (φ y)) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (measures (φ y) (mem_range_self y)).1.continuousAt.comp emb.continuous.continuousAt
  obtain ⟨l,lc,legacy⟩ :=
    c30rTod5_the_same_old_counted_reference_in_the_true_normalized_corner_frame_has_one_globally_continuous_log_phase_correction
      R c φ emb.continuous B D reg h w hp (fun y=>(measures (φ y) (mem_range_self y)).2) wc
  have orb(r:↥(Ioo (0:ℝ) D.a))(y:↥c.val) : ∃ j:H.actualOutsideOpen,
      D.b (r,y)=H.actualOrbitProjection j ∧ ∀s:ℝ,
        G (φ (D.P.eval (s-l y/κ) y)) (r.val*Real.exp (κ*s)) (r.val*Real.exp (-(κ*s)))=
          H.flow.eval (s-l y/κ) j.val := by
    obtain ⟨j,J,E⟩:=legacy r y
    have Rj:j.val=G (φ y) (r.val*Real.exp (l y)) (r.val*Real.exp (-(l y))) := J
    refine ⟨j,E,?_⟩
    intro s
    let t:=s-l y/κ
    have ins : G (φ y) (r.val*Real.exp (l y)) (r.val*Real.exp (-(l y)))∈H.outside := Rj ▸ j.property
    have α : κ*t+l y=κ*s := by
      dsimp [t]
      field_simp [show κ≠0 from kp.ne']
      <;> ring
    have β : -(κ*t)+ -(l y)= -(κ*s) := by linarith only [α]
    have left:Real.exp (κ*t)*(r.val*Real.exp (l y))=r.val*Real.exp (κ*s):=by rw [←α,Real.exp_add];ring
    have right:Real.exp (-(κ*t))*(r.val*Real.exp (-(l y)))=r.val*Real.exp (-(κ*s)):=by rw [←β,Real.exp_add];ring
    have state := mov t y (r.val*Real.exp (l y)) (r.val*Real.exp (-(l y))) ins
    rw [left,right,←Rj] at state
    exact state.symm
  obtain ⟨t,ρ,η,ηp,ηb,aff,dep,room,entire⟩:=
    c30rTod5_the_original_balanced_mixed_material_writer_produces_one_affine_clock_and_reads_the_exact_log_ratio_at_every_actual_positive_normal_pair
      R c D e b bp ba tar read κ kp l lc cont (fun A B' y=>G (φ y) A B') orb
  refine ⟨ch,h,w,κ,t,ρ,η,l,man,qs,ps,hp,kp,ηp,ηb,(fun y Y=>(measures y Y).1),aff,dep,room,mov,showSame,?_,lc,orb,entire⟩
  intro m
  obtain ⟨loc,_,axes₀⟩:=axes m
  exact ⟨loc,axes₀⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_wholly_attained_positive_period_pays_the_whole_affine_log_clock_and_its_angular_bundle_with_the_actual_continuous_old_phase
