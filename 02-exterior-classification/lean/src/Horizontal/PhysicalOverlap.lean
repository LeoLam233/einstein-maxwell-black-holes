import C30RSeatHorizontalForeignFields
import C30RSeatHorizontalGaugeGerm
import C30RSeatHorizontalTransition

namespace EMClassification.Tod3.ChartCovariance
open Set Filter Function StationaryRicci StationaryTransform StationaryPrimitive Tod4
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p q : H.outside}

abbrev ActualAffinePhysicalBox.c30rPositive (W : ActualAffinePhysicalBox H p) (Q : ActualNormalizedErnstPotentials H) :=
  ∀ x∈W.dom,0<Q.o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det
abbrev ActualAffinePhysicalBox.c30rGoodChart (W : ActualAffinePhysicalBox H p) (Q : ActualNormalizedErnstPotentials H) :=
  ActualOriginalRotationChart W.dom W.metric (W.originalErnst Q.a Q.b Q.ψ) (W.originalPhi Q.a Q.b)
    W.originalMaxwell (W.originalCorrected Q.a Q.b)

def ActualAffinePhysicalBox.c30rPrimitive (W : ActualAffinePhysicalBox H p) (Q : ActualNormalizedErnstPotentials H)
    (s : ℝ) (w : SpaceTimeModel→V4) : Prop :=
  (∀ i,ContDiffOn ℝ ∞ (fun y=>w y i) W.dom) ∧
  (∀ y∈W.dom,w y 0=1-actualPhysicalD H Q.a Q.b Q.ψ s (W.read y).val) ∧
  ∀ y∈W.dom,dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=
    registeredPrimitiveTheta (W.c30rU Q) (W.originalCorrected Q.a Q.b) s y

theorem ActualAffinePhysicalBox.c30rPrimitive_exists (W : ActualAffinePhysicalBox H p) (Q : ActualNormalizedErnstPotentials H)
    (A : ActualBoxActionFamily W Q.a Q.b Q.ψ) (s : ℝ) : ∃ w,W.c30rPrimitive Q s w := by
  refine ⟨fun y=>A.primitive.parameter y s,fun i=>(contDiffOn_const.mul (A.primitive.zeroSmooth i)).add
    (contDiffOn_const.mul (A.primitive.halfSmooth i)),?_,fun x hx=>A.primitive.curl x hx s⟩
  intro x hx
  calc
    _ = 1-(registeredAngleDenPoly (W.c30rU Q)).eval x s := A.primitive.normal x hx s
    _ = _ := by rw [actual_registered_den_poly_eval,W.c30rPhysicalChi_read Q s x hx]; rfl

theorem ActualAffinePhysicalBox.c30rPrimitive_read (W : ActualAffinePhysicalBox H p) (Q : ActualNormalizedErnstPotentials H)
    (WO : W.c30rPositive Q) (s : ℝ) (w : SpaceTimeModel→V4) (good : W.c30rPrimitive Q s w)
    (x : SpaceTimeModel) (hx : x∈W.dom) (i j : Ix4) :
    realExteriorChart w x i j=W.pullOriginal (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s) x i j := by
  have e := congrArg (fun K : Two=>K i j) (good.2.2 x hx)
  change dOne _ i j=_ at e
  rw [actual_realEmb_exterior w x (fun k=>((good.1 k x hx).contDiffAt (W.dom_open.mem_nhds hx)).differentiableAt (by simp))] at e
  exact (congrArg Complex.re e).trans (W.physicalTheta_reads_registered Q.o WO Q.a Q.b Q.ψ s x hx i j).symm

theorem c30rOverlapJetUnit (W : ActualAffinePhysicalBox H p) (V : ActualAffinePhysicalBox H q)
    (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel) (hw : x∈W.dom) (hv : f x∈V.dom)
    (df : DifferentiableAt ℝ f x) (read : ∀ᶠ y in 𝓝 x,W.read y=V.read (f y)) :
    IsUnit (actualChartJacobian f x).det := by
  let J := actualChartJacobian f x
  have mt : W.metric x=J.transpose*V.metric (f x)*J := c30rRereadSameOriginalTensor W V H.g f x hw hv df read
  have nd := (W.metric_negative x hw).ne
  apply isUnit_iff_ne_zero.mpr
  intro zero
  apply nd
  change J.det=0 at zero
  rw [mt,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,zero,zero_mul,zero_mul]

def c30rPhysicalOverlap (W : ActualAffinePhysicalBox H p) (V : ActualAffinePhysicalBox H q)
    (Q : ActualNormalizedErnstPotentials H) (s : ℝ) (w v : SpaceTimeModel→V4) (u z : SpaceTimeModel) : Prop :=
  ∃ (U : Set SpaceTimeModel) (f : SpaceTimeModel→SpaceTimeModel) (ζ : SpaceTimeModel→ℝ),
    IsOpen U ∧ Convex ℝ U ∧ u∈U ∧ U⊆W.dom ∧ MapsTo f U V.dom ∧ f u=z ∧
    ContDiffOn ℝ ∞ f U ∧ (∀ x∈U,V.read (f x)=W.read x) ∧
    (∀ x∈U,IsUnit (actualChartJacobian f x).det ∧ fderiv ℝ f x (eAxis 0)=eAxis 0) ∧
    ζ u=0 ∧ ContDiffOn ℝ ∞ ζ U ∧ translationInvariantOn (eAxis 0) ζ U ∧
    (∀ x∈U,HasFDerivAt ζ (c30rGaugeOne (c30rReadOne f v x-w x)) x) ∧
    let t := Real.arccos s
    let Y := c30rTimeShift ζ
    ∀ᶠ x in 𝓝 u, x∈U ∧ Y x∈U ∧ c30rTimeShift (fun y=> -ζ y) (Y x)=x ∧
      (actualChartJacobian Y x).det=1 ∧
      (actualPhysicalChi H Q.a Q.b Q.ψ s (W.read x).val≠0 →
        actualCoordinatePull f (V.c30rMetric Q v t) x=actualCoordinatePull Y (W.c30rMetric Q w t) x ∧
        c30rPull (actualChartJacobian f x) (V.c30rFirst Q v t (f x))=c30rPull (actualChartJacobian Y x) (W.c30rFirst Q w t (Y x)) ∧
        c30rPull (actualChartJacobian f x) (V.c30rSecond Q v t (f x))=c30rPull (actualChartJacobian Y x) (W.c30rSecond Q w t (Y x)))

/-- The map f comes from the TWO original boxes, and the map Y from
the difference of THEIR actual curvatures after pulling to the same
coordinates. The two sides therefore compare the registered fields
of the genuine different local solutions on a common open germ. -/
theorem c30rProvePhysicalOverlap (W : ActualAffinePhysicalBox H p) (V : ActualAffinePhysicalBox H q)
    (Q : ActualNormalizedErnstPotentials H) (WO : W.c30rPositive Q) (VO : V.c30rPositive Q)
    (C : W.c30rGoodChart Q) (s : ℝ) (s0 : 0≤s) (s1 : s≤1)
    (w v : SpaceTimeModel→V4) (cw : W.c30rPrimitive Q s w) (cv : V.c30rPrimitive Q s v)
    (u z : SpaceTimeModel) (hu : u∈W.dom) (hz : z∈V.dom) (same : W.read u=V.read z) :
    c30rPhysicalOverlap W V Q s w v u z := by
  obtain ⟨B,f,bo,bu,bw,bv,fu,fs,read,td⟩ := c30rNativeBoxOverlap W V u z hu hz same
  obtain ⟨e,ep,sub⟩ := Metric.mem_nhds_iff.mp (bo.mem_nhds bu)
  let U := Metric.ball u e
  have us : U⊆B := sub
  have un : u∈U := Metric.mem_ball_self ep
  have uo : IsOpen U := Metric.isOpen_ball
  have uc : Convex ℝ U := convex_ball u e
  have du (x : SpaceTimeModel) (hx : x∈U) : DifferentiableAt ℝ f x :=
    ((fs x (us hx)).contDiffAt (bo.mem_nhds (us hx))).differentiableAt (by simp)
  have rd (x : SpaceTimeModel) (hx : x∈U) : ∀ᶠ y in 𝓝 x,W.read y=V.read (f y) := by
    filter_upwards [bo.mem_nhds (us hx)] with y hy; exact (read y hy).symm
  let ν := c30rReadOne f v
  obtain ⟨vs,vn,vc⟩ := c30rRereadPrimitive W V Q WO VO f U uo (us.trans bw) (fun _ hx=>bv (us hx))
    (fs.mono us) (fun x hx=>read x (us hx)) (fun x hx=>td x (us hx)) s v cv.1 cv.2.1
    (fun y hy=>V.c30rPrimitive_read Q VO s v cv y hy)
  have wn (x : SpaceTimeModel) (hx : x∈W.dom) : w x 0=1-(registeredAngleDenPoly (W.c30rU Q)).eval x s := by
    rw [actual_registered_den_poly_eval,W.c30rPhysicalChi_read Q s x hx]; exact cw.2.1 x hx
  obtain ⟨ct,_,GS,PS,RS,_⟩ := actual_classification_c30r_local_action W.dom W.metric
    (W.originalErnst Q.a Q.b Q.ψ) (W.originalPhi Q.a Q.b) W.originalMaxwell (W.originalCorrected Q.a Q.b)
    C (W.originalPhi_stationary Q.a Q.b Q.aFlow Q.bFlow) W.originalMaxwell_stationary s s0 s1 w cw.1 wn cw.2.2
  let t := Real.arccos s
  have rc (x : SpaceTimeModel) (hx : x∈U) (i j : Ix4) : realExteriorChart ν x i j=realExteriorChart w x i j :=
    (vc x hx i j).trans ((W.physicalTheta_reads_registered Q.o WO Q.a Q.b Q.ψ s x (bw (us hx)) i j).symm.trans
      (W.c30rPrimitive_read Q WO s w cw x (bw (us hx)) i j).symm)
  obtain ⟨ζ,z0,zs,zt,zd,gauge⟩ := c30rComparePrimitiveGerms W.dom U u uo uc un (us.trans bw)
    W.metric (W.c30rU Q) (W.originalPhi Q.a Q.b) W.originalMaxwell (W.originalCorrected Q.a Q.b) s t ct w ν
    (fun i=>(cw.1 i).mono (us.trans bw)) vs (fun x hx=>wn x (bw (us hx)))
    (fun x hx=>(vn x hx).trans (cw.2.1 x (bw (us hx))).symm) rc GS PS RS
  refine ⟨U,f,ζ,uo,uc,un,us.trans bw,(fun _ hx=>bv (us hx)),fu,fs.mono us,(fun x hx=>read x (us hx)),
    fun x hx=>⟨c30rOverlapJetUnit W V f x (bw (us hx)) (bv (us hx)) (du x hx) (rd x hx),td x (us hx)⟩,z0,zs,zt,zd,?_⟩
  filter_upwards [gauge] with x h
  obtain ⟨hx,ry,inv,det,phys⟩ := h
  refine ⟨hx,ry,inv,det,?_⟩
  intro reg
  obtain ⟨mg,pg,rg⟩ := phys (fun e=>reg ((W.c30rPhysicalChi_read Q s x (bw (us hx))).symm.trans e))
  obtain ⟨mc,pc,rc'⟩ := c30rRotatedFieldsForeignChart W V Q WO VO f x (bw (us hx)) (bv (us hx)) (du x hx)
    (rd x hx) (td x (us hx)) v t
  exact ⟨mc.symm.trans mg,pc.symm.trans pg,rc'.symm.trans rg⟩

#print axioms ActualAffinePhysicalBox.c30rPrimitive_exists
#print axioms c30rProvePhysicalOverlap
end
end EMClassification.Tod3.ChartCovariance
