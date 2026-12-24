import C30RTod5TheRealTwoAxisFlightReadsTheOldStationaryProductAsTheVerySameSignedRindlerTransitionOnAnOpenGerm
import C30RTod5EverySignedTerminalCoordinateReadsItsOriginalOrbitsLiteralLogarithmAndAngleOnBothPhysicalPages
import C30RTod5TheActualInnerAndOuterSwitchRadiiAreExactlyUnroundedOnBothPagesWithTheirTrueSignedRadialDerivativeR3

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

private theorem actual_inner_positive_signed_gap_reverses_its_own_original_depth
    (head cut z u:ℝ)(hc:head<cut)(zu:z≤cut)(un:u≠0)
    (hu:|u|=(c30rTod5PhysicalDepthGap false cut head)⁻¹*c30rTod5PhysicalDepthGap false cut z):
    -Real.log (c30rTod5NativeSignedAffineRadius false (c30rTod5OriginalRatioScale false cut)
       (c30rTod5PhysicalDepthGap false cut head)⁻¹ u)=z :=by
  have zl:z<cut:=by
    apply lt_of_le_of_ne zu
    intro eq
    rw [eq] at hu
    have zz:c30rTod5PhysicalDepthGap false cut cut=0:=by simp [c30rTod5PhysicalDepthGap]
    rw [zz,mul_zero] at hu
    exact un (abs_eq_zero.mp hu)
  have r:=c30rTod5_the_signed_gap_of_the_same_original_log_point_reads_its_exact_physical_radius false head cut z zl hc u hu
  rw [r]
  change -Real.log (Real.exp (-z))=z
  rw [Real.log_exp,neg_neg]

/-- The old physical metric in the signed switch has the Rindler
composition on an open neighbourhood furnished by the actual charts.
The neighbourhood is built from the positive real wedge, and its
angular label is the same true angle on both copies of the filling. -/
theorem c30rTod5_the_true_signed_mixed_switch_itself_pays_the_entire_original_wedge_germ
    {I K:Type*}[Fintype I][TopologicalSpace K]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:∀i,OpenPartialHomeomorph (C30RBase H) (ℝ×Y i))(c head:I→ℝ)
    (p:I→OpenPartialHomeomorph ℝ ℝ)(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
    {φ:I→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (B:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H)) (C30RBase H) (Σ i,J i) Ω)
    (dom:∀j,(B.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(B.terminal j).source→
      ((B.terminal j q).1.val,(B.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (j:Σi,J i)(hc:head j.1<c j.1)
    (rr:∀x,p j.1 x=(c30rTod5PhysicalDepthGap false (c j.1) (head j.1))⁻¹*
      c30rTod5PhysicalDepthGap false (c j.1) x)
    (l:ℝ)(mark:Y j.1≃ₜK)(G:Ω×K→M)(κ η:ℝ)(P:StationaryFlow (Y j.1))
    (ps:Continuous (fun z:ℝ×Y j.1=>P.eval z.1 z.2))
    (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (G ((r,r),mark y))=
        G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)))
    (event:∀s>l,∀y:Y j.1,(N.product (0,(e j.1).symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y))
    (k:K)(A:OriginalCountedPhysicalRindlerPatch H G κ k)
    (angle:∀a∈(θ j.1 j.2).target,(θ j.1 j.2).symm a=mark.symm (A.θ.symm a))
    (d:ℝ)(dn:d≠0)(a:Ω)(atgt:a∈A.θ.target):
    let C:=B.closedWrittenDoubleCover.repackNative L
    let b:=C.chart (.inr j)
    let rad:=c30rTod5NativeSignedAffineRadius false (c30rTod5OriginalRatioScale false (c j.1))
      (c30rTod5PhysicalDepthGap false (c j.1) (head j.1))⁻¹
    let q(z:SpaceModel):C30RBase H:=(b.symm z).val.2.val
    let x:=actualAxisRepack.symm (0,L (d,a))
    let motion(t:ℝ×Ω):Ω:=A.θ (mark (P.eval t.1 (mark.symm (A.θ.symm t.2))))
    let F:=c30rTod5LiteralSignedMixedRindlerTransition L κ rad motion
    let V (z : E):M:=(N.product ((actualAxisRepack z).1,q (actualAxisRepack z).2)).val
    L (d,a)∈b.target → rad d∈Ioo (0:ℝ) η → l< -Real.log (rad d) →
    c30rTod5CanonicalTravelSlots.symm (rad d,rad d,a)∈A.O →
    V=ᶠ[𝓝 x] (A.X∘F) :=by
  intro C b rad q x motion F V tar rp dep inO
  let R:=c30rTod5AbsoluteStationarySignedTravelSlots L
  have rx:R x=(0,(d,a)):=by
    change ((actualAxisRepack x).1,L.symm (actualAxisRepack x).2)=_
    unfold x
    rw [ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
  let s (z : E):= (R z).2.2
  let r (z : E):=rad (R z).2.1
  let y (z : E):=mark.symm (A.θ.symm (s z))
  let v (z : E):=mark (P.eval (R z).1 (y z))
  let nor (z : E):Ω:=(r z*Real.exp (κ*(R z).1),r z*Real.exp (-(κ*(R z).1)))
  have sx:s x=a:=by unfold s; rw [rx]
  have r0:r x=rad d:=by unfold r; rw [rx]
  have v0:v x=A.θ.symm a:=by
    dsimp only [v,y]
    rw [rx]
    change mark (P.eval 0 (mark.symm (A.θ.symm (s x))))=_
    rw [P.zero,mark.apply_symm_apply,sx]
  have vx:v x∈A.θ.source:=v0.symm ▸ A.θ.map_target atgt
  have m0:motion ((R x).1,s x)=a:=by
    change A.θ (v x)=a
    rw [v0,A.θ.right_inv atgt]
  have nx:nor x=(rad d,rad d):=by
    dsimp only [nor]
    rw [rx,r0]
    simp
  have rC:Continuous r:=by
    have f:Continuous (rad:ℝ→ℝ):=by
      change Continuous (fun u:ℝ=>c30rTod5OriginalRatioScale false (c j.1)/4+
        |u|/(c30rTod5PhysicalDepthGap false (c j.1) (head j.1))⁻¹)
      fun_prop
    exact f.comp (R.continuous.snd.fst)
  have nt:Continuous nor:=by unfold nor; fun_prop
  have vC:ContinuousAt v x:=mark.continuous.continuousAt.comp
    (ps.continuousAt.comp (R.continuous.continuousAt.fst.prodMk
      (mark.symm.continuous.continuousAt.comp
        ((A.θ.symm.continuousAt atgt).comp_of_eq
          (R.continuous.continuousAt.snd.snd) sx))))
  have MC:ContinuousAt (A.θ∘v) x:=(A.θ.continuousAt vx).comp vC
  have Fc:ContinuousAt F x:=by
    change ContinuousAt (fun z:E=> c30rTod5CanonicalTravelSlots.symm ((nor z).1,(nor z).2,A.θ (v z))) x
    exact c30rTod5CanonicalTravelSlots.symm.continuous.continuousAt.comp
      (nt.continuousAt.fst.prodMk (nt.continuousAt.snd.prodMk MC))
  have fx:F x=c30rTod5CanonicalTravelSlots.symm (rad d,rad d,a):=by
    change c30rTod5CanonicalTravelSlots.symm ((nor x).1,(nor x).2,motion ((R x).1,s x))=_
    rw [nx,m0]
  have tcont:ContinuousAt (fun z:E=>(actualAxisRepack z).2) x:=actualAxisRepack.continuous.continuousAt.snd
  have xT:(actualAxisRepack x).2∈b.target:=by
    unfold x
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact tar
  have tU:∀ᶠ z:E in 𝓝 x,(actualAxisRepack z).2∈b.target:=
    tcont (b.open_target.mem_nhds xT)
  have du:∀ᶠ z:E in 𝓝 x,(R z).2.1≠0:=
    (R.continuous.snd.fst.continuousAt) (isClosed_singleton.isOpen_compl.mem_nhds (by
      change (R x).2.1∈({0}:Set ℝ)ᶜ
      rw [rx]
      exact dn))
  have pU:∀ᶠ z:E in 𝓝 x,r z∈Ioo (0:ℝ) η:=rC.continuousAt (isOpen_Ioo.mem_nhds (r0.symm ▸ rp))
  have pL:∀ᶠ z:E in 𝓝 x,l< -Real.log (r z):=by
    have ra:r x≠0:=ne_of_gt (by rw [r0];exact rp.1)
    have cn:ContinuousAt (fun z:E=>-Real.log (r z)) x:=
      ((Real.continuousAt_log ra).comp rC.continuousAt).neg
    exact cn (Ioi_mem_nhds (show l< -Real.log (r x) by rw [r0];exact dep))
  have mov:∀ᶠ z:E in 𝓝 x,v z∈A.θ.source:=vC (A.θ.open_source.mem_nhds vx)
  have range:∀ᶠ z:E in 𝓝 x,nor z∈truePositiveNormalSquare η:=by
    have openS:IsOpen (truePositiveNormalSquare η):=isOpen_Ioo.prod isOpen_Ioo
    exact nt.continuousAt (openS.mem_nhds (by rw [nx]; exact ⟨rp,rp⟩))
  have inside:∀ᶠ z:E in 𝓝 x,F z∈A.O:=Fc (A.O.isOpen.mem_nhds (fx.symm ▸ inO))
  apply c30rTod5_the_signed_original_stationary_product_is_the_same_physical_rindler_writer_on_its_whole_positive_germ
    N (e j.1) l mark G κ η P flight event k A L rad q x
  filter_upwards [tU,du,pU,pL,mov,range,inside] with z tz nz pz lz mz wz oz
  refine ⟨pz,lz,?_,mz,wz,oz⟩
  let f:=L.symm (actualAxisRepack z).2
  have fz:L f=(actualAxisRepack z).2:=L.apply_symm_apply _
  have Fz:(R z).2=f:=rfl
  obtain ⟨_,fw,fa,eq,old,up⟩:=
    c30rTod5_the_same_signed_terminal_inverse_reads_its_actual_old_orbit_using_exactly_its_own_log_and_angle_columns
      e c p θ D L B dom read j f (by rw [fz];exact tz)
  change q (actualAxisRepack z).2=(e j.1).symm (-Real.log (r z),y z)
  have up':(p j.1).symm |f.1|≤c j.1:=by rw [eq] at up;exact up
  have absf:|f.1|=(c30rTod5PhysicalDepthGap false (c j.1) (head j.1))⁻¹*
      c30rTod5PhysicalDepthGap false (c j.1) ((p j.1).symm |f.1|):=
    ((p j.1).right_inv fw).symm.trans (rr _)
  have readDepth:-Real.log (r z)=(p j.1).symm |f.1|:=
    actual_inner_positive_signed_gap_reverses_its_own_original_depth (head j.1) (c j.1)
      ((p j.1).symm |f.1|) f.1 hc up' (by simpa only [Fz] using nz) absf
  have readAngle:y z=(θ j.1 j.2).symm f.2:=(angle f.2 fa).symm
  rw [readDepth,readAngle]
  exact (by simpa only [fz] using old.symm)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_signed_mixed_switch_itself_pays_the_entire_original_wedge_germ
