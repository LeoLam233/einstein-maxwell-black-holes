import integration_tod3.SpinActualPhysicalOrientationFrame
import integration_tod3.SpinActualNativeEveryOrientedOverlap

/-! Every genuine overlap of the oriented original spatial metric
has an actual smooth Spin(3) lift near every physical point. It is
produced by the four Cayley charts of the same SO(3) rotation of the
native metric, including when the two native coordinates have opposite
handedness. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000

variable {M : Type*} [TopologicalSpace M]

def ActualSpatialMetricAtlas.signedSpinRotation (A : ActualSpatialMetricAtlas M)
    (o : RestActualSpatialClosedOrientedTwo A) (p q : M) (y : SpaceModel) : SpinRealMatrix :=
  let z := A.transition p q y
  actualPhysicalOrientedSpinCoframe (o.sign q z) (A.metric q z)*
    actualSpatialJacobian (A.transition p q) y*actualPhysicalOrientedSpinFrame (o.sign p y) (A.metric p y)

theorem ActualSpatialMetricAtlas.actual_local_signed_spin_lift
    (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source))
    (p q : M) (y : SpaceModel) (hy : y∈(A.chart p).target) (hy' : (A.chart p).symm y∈(A.chart q).source) :
    ∃ L : SpaceModel→NativeSpinQuaternion,ContDiffAt ℝ ∞ (fun w=>(L w).1) y ∧
      (∀ i,ContDiffAt ℝ ∞ (fun w=>(L w).2 i) y) ∧
      ∀ᶠ w in 𝓝 y,nativeSpinQNorm (L w)=1 ∧
        nativeSpinQMatrix (L w)=A.signedSpinRotation o p q w ∧
        actualPhysicalOrientedSpinCoframe (o.sign q (A.transition p q w)) (A.metric q (A.transition p q w))*
          actualSpatialJacobian (A.transition p q) w=
        nativeSpinQMatrix (L w)*actualPhysicalOrientedSpinCoframe (o.sign p w) (A.metric p w) := by
  let P := A.chart p
  let Q := A.chart q
  let U := P.target∩P.symm ⁻¹' Q.source
  let T := A.transition p q
  let z := T y
  let C := A.signedSpinRotation o p q
  have Uo : IsOpen U := P.symm.continuousOn.isOpen_inter_preimage P.open_target Q.open_source
  have yU : y∈U := ⟨hy,hy'⟩
  have TU (w : SpaceModel) (hw : w∈U) : T w∈Q.target := Q.map_source hw.2
  have D : ContDiffAt ℝ ∞ T y := (diff p q y yU).contDiffAt (Uo.mem_nhds yU)
  have zQ : z∈Q.target := TU y yU
  have signed (w : SpaceModel) (hw : w∈U) :
      (C w).transpose*C w=1 ∧ (C w).det=1 ∧
      actualPhysicalOrientedSpinCoframe (o.sign q (T w)) (A.metric q (T w))*
        actualSpatialJacobian T w=C w*actualPhysicalOrientedSpinCoframe (o.sign p w) (A.metric p w) := by
    let x := P.symm w
    have xs : x∈P.source := P.map_target hw.1
    have xp : P x=w := P.right_inv hw.1
    have xq : Q x=T w := rfl
    have H := A.signed_rotation_reads_true_overlap o xs hw.2
      (unit p _ (P.map_source xs)) (unit q _ (Q.map_source hw.2))
      (sym p _ (P.map_source xs)) (sym q _ (Q.map_source hw.2))
      (pos p _ (P.map_source xs)) (pos q _ (Q.map_source hw.2))
    change (let g := A.metric p (P x); let h := A.metric q (Q x)
      let J := actualSpatialJacobian T (P x); let s := o.sign p (P x); let t := o.sign q (Q x)
      let P₀ := actualPhysicalOrientedSpinCoframe s g; let Q₀ := actualPhysicalOrientedSpinCoframe t h
      let R := Q₀*J*actualPhysicalOrientedSpinFrame s g
      R.transpose*R=1 ∧ R.det=1 ∧ Q₀*J=R*P₀) at H
    rw [xp,xq] at H
    exact H
  have fd : ContDiffAt ℝ ∞ (fderiv ℝ T) y := D.fderiv_right (by simp)
  have jD (i j : Ix3) : ContDiffAt ℝ ∞ (fun w=>actualSpatialJacobian T w i j) y := by
    simp only [actualSpatialJacobian,actual_spatial_transfer_axis]
    exact (PiLp.proj 2 (fun _ : Ix3=>ℝ) i).contDiff.contDiffAt.comp y (fd.clm_apply contDiffAt_const)
  have diagD (p : M) (a : SpaceModel) (ha : a∈(A.chart p).target) (i j : Ix3) :
      ContDiffAt ℝ ∞ (fun w=>actualSpinFrameOrientation (o.sign p w) i j) a := by
    have H : ContDiffAt ℝ ∞ (fun _ : SpaceModel=>actualSpinFrameOrientation (o.sign p a) i j) a :=
      contDiffAt_const
    exact H.congr_of_eventuallyEq ((o.signLocal p a ha).mono
      (fun w hw=>congrArg (fun s : ℝ=>actualSpinFrameOrientation s i j) hw))
  have F0 (i j : Ix3) : ContDiffAt ℝ ∞ (fun w=>actualPhysicalOrientedSpinFrame (o.sign p w) (A.metric p w) i j) y :=
    actual_spin_real_matrix_product_smooth (fun w=>actualSpinFrame (A.metric p w))
      (fun w=>actualSpinFrameOrientation (o.sign p w)) y
      (fun i j=>by
        have R := (actual_native_spin_frames_smooth _ _ (A.metricSmooth p) (sym p) (pos p)).2 i j y hy
        exact R.contDiffAt (P.open_target.mem_nhds hy)) (diagD p y hy) i j
  have P0 (i j : Ix3) : ContDiffAt ℝ ∞ (fun w=>actualPhysicalOrientedSpinCoframe (o.sign q (T w)) (A.metric q (T w)) i j) y := by
    have H : ContDiffAt ℝ ∞ (fun w=>actualPhysicalOrientedSpinCoframe (o.sign q w) (A.metric q w) i j) z :=
      actual_spin_real_matrix_product_smooth (fun w=>actualSpinFrameOrientation (o.sign q w))
        (fun w=>actualSpinCoframe (A.metric q w)) z (diagD q z zQ)
        (fun i j=>by
          have R := (actual_native_spin_frames_smooth _ _ (A.metricSmooth q) (sym q) (pos q)).1 i j z zQ
          exact R.contDiffAt (Q.open_target.mem_nhds zQ)) i j
    exact H.comp y D
  have CD (i j : Ix3) : ContDiffAt ℝ ∞ (fun w=>C w i j) y :=
    actual_spin_real_matrix_product_smooth
      (fun w=>actualPhysicalOrientedSpinCoframe (o.sign q (T w)) (A.metric q (T w))*actualSpatialJacobian T w)
      (fun w=>actualPhysicalOrientedSpinFrame (o.sign p w) (A.metric p w)) y
      (actual_spin_real_matrix_product_smooth _ _ y P0 jD) F0 i j
  obtain ⟨L,LS,LV,LR⟩ := actual_spin_local_lift_for_every_oriented_frame_overlap C y CD
    ((Uo.eventually_mem yU).mono (fun w hw=>(signed w hw).1)) (signed y yU).2.1
  refine ⟨L,LS,LV,?_⟩
  filter_upwards [LR,Uo.eventually_mem yU] with w tr hw
  have B := (signed w hw).2.2
  rw [←tr.2] at B
  exact ⟨tr.1,tr.2,B⟩

#print axioms ActualSpatialMetricAtlas.actual_local_signed_spin_lift
end
end EMClassification.Tod3.SpinClifford
