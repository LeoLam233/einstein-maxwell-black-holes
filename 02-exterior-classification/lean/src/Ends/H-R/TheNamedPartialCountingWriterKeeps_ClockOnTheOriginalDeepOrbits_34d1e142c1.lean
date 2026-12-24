import C30RTod5TheSameBalancedMixedEndHasAnActualWholeAffineClockReadingEveryPhysicalPositiveNormalPairAndItsExactOrbitDepthR2
import C30RSeatEndsTheOriginalPartlyMissingCountedReferenceKeepsItsOwnFuturePointingPhysicalNormalTimeAndEverySmoothFourDimensionalStationaryReaderOnTheFullPositiveStrip

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology WedgeEdge ClassificationInput Tod4
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The positive square of the true partly missing tube has its actual
balanced stationary form. Extend the *reads* to arbitrary positive
ratios only by sending its existing diagonal events by the original
stationary group, not by adding absent material vertices to spacetime.
The resulting global scalars read the same A,B on the old positive
room, even though a corner at A=B=0 need not be an event of M. -/
theorem the_same_real_counted_partial_logarithmic_clock_retains_its_literal_orbit_reader_and_material_return_on_the_whole_positive_square
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    [ChartedSpace RealAnglePlane (edgeOf R.sectionSet)]
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet)) (bOrig:U→H.originalPhysicalSeparatedDoubleSurface)
    (Bpick:(x:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark x.val)
    (c:edgeComponents R.sectionSet) (D:PhysicalReferenceForOneOriginalMark R c)
    (model:OriginalOwnedFutureMeasuredPartialEndModel R c P k U bOrig Bpick D)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (b:ℝ) (bp:0<b) (ba:b<D.a)
    (target:e.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val))
    (read:∀s,-Real.log b<s→∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),
      r.val=Real.exp (-s)∧e.symm (s,y)=D.b (r,y)) :
    ∃ co:IsOpen c.val,let room:TopologicalSpace.Opens (edgeOf R.sectionSet):=⟨c.val,co⟩
    letI : ChartedSpace RealAnglePlane ↥c.val:=inferInstanceAs (ChartedSpace RealAnglePlane room)
    ∃ (κ T a d η δ:ℝ) (G:(ℝ×ℝ)×↥c.val→M) (W:ℝ→ℝ→↥c.val→M) (t ρ:M→ℝ),
      IsManifold 𝓘(ℝ,RealAnglePlane) ∞ ↥c.val ∧
      (∀z:U,z.val∈c.val→let m:=bOrig z;let p:=m.val.point
         H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→
           H.framePush T p ((Bpick m).gaugedOutgoing u)=a • (Bpick m).gaugedOutgoing u ∧
           H.framePush T p ((Bpick m).gaugedIncoming u)=a⁻¹ • (Bpick m).gaugedIncoming u) ∧
      0<κ ∧ 0<T ∧ 1<a ∧ κ=Real.log a/T ∧ 0<η ∧ η≤b ∧ b<d ∧ (∀y,D.P.eval T y=y) ∧
      (∀p∈truePositiveNormalSquare d,∀y,G (p,y)∈H.outside) ∧
      (∀p∈truePositiveNormalSquare d,(a*p.1,p.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (p,y))=G ((a*p.1,p.2/a),y)) ∧
      (∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,∃p:H.actualOutsideOpen,p.val=G ((z.1.val,z.1.val),z.2) ∧ D.b z=H.actualOrbitProjection p) ∧
      OriginalMeasuredPartialSectorReaders R c P k U bOrig Bpick T a D.P G ∧
      0<δ ∧ δ≤D.use ∧
      (let J:=fun z:ℝ×ℝ×↥c.val=>H.flow.eval z.2.1 (G ((z.1,z.1),D.P.eval (-z.2.1) z.2.2))
       ∀r∈Ioo (0:ℝ) δ,∀(s:ℝ)(y:↥c.val),
        let v:ℝ×ℝ×↥c.val:=(r,s,y);let L:=RModel.prod (RModel.prod 𝓘(ℝ,RealAnglePlane))
        (∃K:OpenPartialHomeomorph (ℝ×ℝ×↥c.val) M,v∈K.source ∧ J=ᶠ[𝓝 v]K ∧
           ContMDiffAt L STModel ∞ J v ∧ ContMDiffAt STModel L ∞ K.symm (J v)) ∧
        FutureCausal H.g H.timeDirection (J v) (velocity (fun u:ℝ=>J (r,u,y)) s)) ∧
      (∀ A B:ℝ, (A,B)∈truePositiveNormalSquare d→∀y:↥c.val,W A B y=G ((A,B),y)) ∧
      (∀ p∈H.outside,∀s,t (H.flow.eval s p)=s+t p ∧ ρ (H.flow.eval s p)=ρ p) ∧
      (∀ p:H.actualOutsideOpen,ρ p.val=Real.exp (-(e (H.actualOrbitProjection p)).1)) ∧
      (∀ A B:ℝ,0<A→0<B→Real.sqrt (A*B)<η→∀y:↥c.val,
        W A B y∈H.outside ∧ ρ (W A B y)=Real.sqrt (A*B) ∧ t (W A B y)=(Real.log A-Real.log B)/(2*κ)) ∧
      (∀r>0,∀s y, W (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) y=
        H.flow.eval s (G ((r,r),D.P.eval (-s) y))) ∧
      ∀ p:H.actualOutsideOpen,H.actualOrbitProjection p∈e.source→
        Real.exp (-(e (H.actualOrbitProjection p)).1)<η→
        ∃ (r s:ℝ)(y:↥c.val),r=Real.exp (-(e (H.actualOrbitProjection p)).1)∧0<r∧r<η∧
          p.val=W (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) y := by
  classical
  unfold OriginalOwnedFutureMeasuredPartialEndModel at model
  obtain ⟨co,T,a,κ,F,G,d,man,Tp,ap,kp,rate,dp,hF,hD,period,ids,PS,ax,inside,move,polar,phys,pack,strip⟩:=model
  let room:TopologicalSpace.Opens (edgeOf R.sectionSet):=⟨c.val,co⟩
  letI : ChartedSpace RealAnglePlane ↥c.val:=inferInstanceAs (ChartedSpace RealAnglePlane room)
  let P₀:=D.P
  let W(A B:ℝ)(y:↥c.val):M :=
    let r:=Real.sqrt (A*B);let s:=(Real.log A-Real.log B)/(2*κ)
    H.flow.eval s (G ((r,r),P₀.eval (-s) y))
  have bd:b<d:=ba.trans_le hD
  have cont(y:↥c.val):Continuous (fun t:ℝ=>P₀.eval t y) := by
    have Carg:Continuous (fun s:ℝ=>(s,y)):=continuous_id.prodMk continuous_const
    have cc:=PS.continuous.comp Carg
    change Continuous (fun t:ℝ=>D.P.eval t y)
    rw [hF]
    exact cc
  have lograd(A B:ℝ)(Ap:0<A)(Bp:0<B):Real.log (Real.sqrt (A*B))=(Real.log A+Real.log B)/2 := by
    rw [Real.log_sqrt (mul_pos Ap Bp).le,Real.log_mul Ap.ne' Bp.ne']
  have actual(A B:ℝ)(AB:(A,B)∈truePositiveNormalSquare d)(y:↥c.val):W A B y=G ((A,B),y) := by
    have pp:0<A∧0<B:=⟨AB.1.1,AB.2.1⟩
    have rp:0<Real.sqrt (A*B):=Real.sqrt_pos.2 (mul_pos pp.1 pp.2)
    have e:Real.log (A/Real.sqrt (A*B))/κ=(Real.log A-Real.log B)/(2*κ):=by
      rw [Real.log_div pp.1.ne' rp.ne',lograd A B pp.1 pp.2]
      field_simp
      <;> ring
    have h := (polar (A,B) AB y).2.2
    change G ((A,B),y)=H.flow.eval (Real.log (A/Real.sqrt (A*B))/κ)
      (G ((Real.sqrt (A*B), Real.sqrt (A*B)),F.eval (-(Real.log (A/Real.sqrt (A*B))/κ)) y)) at h
    rw [e,←hF] at h
    exact h.symm
  have Ws(r:ℝ)(rp:0<r)(s:ℝ)(y:↥c.val):
      W (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) y=H.flow.eval s (G ((r,r),P₀.eval (-s) y)) := by
    dsimp only [W]
    have zero:Real.exp (κ*s)*Real.exp (-(κ*s))=1:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    have prod:(r*Real.exp (κ*s))*(r*Real.exp (-(κ*s)))=r^2:=by
      calc
        _=r^2*(Real.exp (κ*s)*Real.exp (-(κ*s))):=by ring
        _=_:=by rw [zero,mul_one]
    have time:(Real.log (r*Real.exp (κ*s))-Real.log (r*Real.exp (-(κ*s))))/(2*κ)=s:=by
      rw [Real.log_mul rp.ne' (Real.exp_pos _).ne',Real.log_mul rp.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
      field_simp
      <;> ring
    rw [prod,Real.sqrt_sq rp.le,time]
  have orb(r:↥(Ioo (0:ℝ) D.a))(y:↥c.val):
      ∃ j:H.actualOutsideOpen,D.b (r,y)=H.actualOrbitProjection j ∧
        ∀s:ℝ,W (r.val*Real.exp (κ*s)) (r.val*Real.exp (-(κ*s))) (P₀.eval (s-(0:ℝ)/κ) y)=H.flow.eval (s-(0:ℝ)/κ) j.val := by
    obtain ⟨j,je,bo⟩:=phys (r,y)
    refine ⟨j,bo,?_⟩
    intro s
    rw [zero_div,sub_zero,Ws r.val r.property.1 s,←P₀.add,neg_add_cancel,P₀.zero,←je]
  obtain ⟨t,ρ,η,ηp,ηb,aff,dep,rooms,cov⟩:=
    c30rTod5_the_original_balanced_mixed_material_writer_produces_one_affine_clock_and_reads_the_exact_log_ratio_at_every_actual_positive_normal_pair
      R c D e b bp ba target read κ kp (fun _=>0) continuous_const cont W orb
  obtain ⟨δ,δp,δuse,trueStrip⟩:=strip
  have mult:Real.exp (κ*T)=a:=by rw [rate,div_mul_cancel₀ _ Tp.ne',Real.exp_log (zero_lt_one.trans ap)]
  have pair (p:ℝ×ℝ):clockedOriginalNormalMove κ T p=(a*p.1,p.2/a):=by
    apply Prod.ext
    · change Real.exp (κ*T)*p.1=a*p.1;rw [mult]
    · change Real.exp (-(κ*T))*p.2=p.2/a;rw [Real.exp_neg,mult,div_eq_mul_inv,mul_comm]
  have ret(p:ℝ×ℝ)(hp:p∈truePositiveNormalSquare d)(hp':(a*p.1,p.2/a)∈truePositiveNormalSquare d)(y:↥c.val):
      H.flow.eval T (G (p,y))=G ((a*p.1,p.2/a),y):=by
    have h:=move T p hp ((pair p).symm ▸ hp') y
    rw [pair,period] at h
    exact h
  exact ⟨co,κ,T,a,d,η,δ,G,W,t,ρ,man,ax,kp,Tp,ap,rate,ηp,ηb,bd,(hF ▸ period),fun p hp y=>(inside p hp y).1,ret,phys,(hF ▸ pack),δp,δuse,(hF ▸ trueStrip),actual,aff,dep,rooms,Ws,cov⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_real_counted_partial_logarithmic_clock_retains_its_literal_orbit_reader_and_material_return_on_the_whole_positive_square
