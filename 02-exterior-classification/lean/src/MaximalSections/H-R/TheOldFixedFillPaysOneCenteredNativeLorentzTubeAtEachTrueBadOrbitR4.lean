import C30RTod5ActualStationaryGraphRecenteringPreservesItsWholeOriginalEquationR2
import C30RTod5JointPhysicalADMAtlas
import C30RLead14NativeFiniteOldPriceR2
import C30RTod5OriginalNormalOrientationR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section

variable {B : Type*} [TopologicalSpace B]

def c30rTod5CenteredNativeADMTiltTube (s r : ℝ) : Set (ℝ×SpaceTimeModel) :=
  (fun z : ℝ×SpaceTimeModel=>(z.1,(actualAxisRepack z.2).2)) ⁻¹'
    ball (s,(0:SpaceModel)) r

/-- The same original filled matrix, in an affine chart recentered
over the chosen physical orbit. All times in a real product tube
are included; the small radius limits only the parameter and the
native spatial coordinate. -/
structure C30RTod5OriginalCenteredOldADMTilt
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (p : B) (x : SpaceModel) (s : ℝ) where
  v : SpaceModel
  r : ℝ
  δ : ℝ
  a : ℝ
  rp : 0<r
  dp : 0<δ
  ap : 0<a
  source : closedBall x (r/2)⊆(A.chart p).target
  physical : ∀ z∈c30rTod5CenteredNativeADMTiltTube s r,
    let y := x+(actualAxisRepack z.2).2
    let g := c30rTod5ActualCenteredStationaryMetric (D.metricAt z.1 p) x
    y∈(A.chart p).target ∧ g z.2=D.metricAt z.1 p (actualFillingNativeADMRead p y) ∧
    (g z.2).det<0 ∧
    (∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ u v,chartB g z.2 u v=graphMinkowskiPair (J u) (J v)) ∧
    chartB g z.2 (actualAxisRepack.symm (1,v)) (actualAxisRepack.symm (1,v))≤ -δ^2 ∧
    ∀ i j,|g z.2 i j|≤a
  jet : ∀ i j,ContDiffOn ℝ ∞
    (fun z : ℝ×SpaceTimeModel=>
      c30rTod5ActualCenteredStationaryMetric (D.metricAt z.1 p) x z.2 i j)
    (c30rTod5CenteredNativeADMTiltTube s r)

theorem c30rTod5_actual_centered_native_ADM_tilt_tube_is_open (s r : ℝ) :
    IsOpen (c30rTod5CenteredNativeADMTiltTube s r) :=
  isOpen_ball.preimage (continuous_fst.prodMk (continuous_snd.comp
    (actualAxisRepack.continuous.comp continuous_snd)))

/-- At every actual orbit in the old temporal filling, choose a
future timelike affine vertical and one entire native spacetime
tube with coefficient bounds. The choice is made before considering
where the finite graphs sit in height. -/
theorem c30rTod5_the_true_old_filled_metric_constructs_its_own_centered_affine_regular_tube_on_the_same_orbit
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (Lor : ∀ t p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt t p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (p : B) (x : SpaceModel) (X : x∈(A.chart p).target) (s : ℝ)
    (tem : ((D.metricAt s p (actualFillingNativeADMRead p x))⁻¹) 0 0<0) :
    Nonempty (C30RTod5OriginalCenteredOldADMTilt A D p x s) := by
  let z₀ := actualFillingNativeADMRead p x
  let R := C30RLead14ActualStationaryChartRoom A p
  let G := fun t=>D.metricAt t p
  obtain ⟨Ro,GS,GD,GT,gFrame⟩ := c30rLead14_entire_same_real_ADM_family_has_its_joint_physical_rooms A D Lor p
  have E₀ : (s,z₀)∈R := by
    change (actualAxisRepack z₀).2∈(A.chart p).target
    simpa only [z₀,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply] using X
  obtain ⟨v,δ,a,δp,ap,V⟩ := c30rLead14_joint_written_old_family_chooses_one_regular_tilt_before_its_graphs
    G R Ro GS s z₀ E₀ (isUnit_iff_ne_zero.mpr (GD (s,z₀) E₀).ne) tem
  let j := fun q : ℝ×SpaceModel=>(q.1,actualFillingNativeADMRead p (x+q.2))
  have jD : ContDiff ℝ ∞ j :=
    contDiff_fst.prodMk
      (actualAxisRepack.symm.contDiff.comp (contDiff_const.prodMk (contDiff_const.add contDiff_snd)))
  have j0 : j (s,0)=(s,z₀) := by simp [j,z₀]
  have all : ∀ᶠ q in 𝓝 (s,(0:SpaceModel)),j q∈R∧
      chartB (G (j q).1) (j q).2 (actualAxisRepack.symm (1,v)) (actualAxisRepack.symm (1,v))≤ -δ^2 ∧
      ∀ i k,|G (j q).1 (j q).2 i k|≤a := by
    have jl : Tendsto j (𝓝 (s,(0:SpaceModel))) (𝓝 (s,z₀)) := j0 ▸ jD.continuous.continuousAt.tendsto
    exact jl.eventually ((Ro.eventually_mem E₀).and V)
  obtain ⟨r,rp,room⟩ := Metric.mem_nhds_iff.mp all
  let U := c30rTod5CenteredNativeADMTiltTube s r
  let b := fun z : ℝ×SpaceTimeModel=>(z.1,(actualAxisRepack z.2).2)
  let f := j∘b
  have bD : ContDiff ℝ ∞ b := contDiff_fst.prodMk
    (contDiff_snd.comp (actualAxisRepack.contDiff.comp contDiff_snd))
  have fR : MapsTo f U R := fun q Q=>(room Q).1
  let G₁ := fun t=>c30rTod5ActualCenteredStationaryMetric (G t) x
  have exactM (q : ℝ×SpaceTimeModel) (Q : q∈U) :
      G₁ q.1 q.2=G (f q).1 (f q).2 :=
    c30rTod5_centered_stationary_metric_exactly_keeps_the_original_matrix_on_its_actual_room
      (G q.1) x q.2 (GT (f q) (fR Q))
  have source : closedBall x (r/2)⊆(A.chart p).target := by
    intro y Y
    have t : (s,y-x)∈ball (s,(0:SpaceModel)) r := by
      apply mem_ball.mpr
      have h : dist y x≤r/2 := mem_closedBall.mp Y
      change dist ((s,y-x) : ℝ×SpaceModel) (s,0)<r
      rw [Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _)]
      exact (by rwa [dist_eq_norm] at h : ‖y-x‖≤r/2).trans_lt (half_lt_self rp)
    have k := (room t).1
    change (actualAxisRepack (actualFillingNativeADMRead p (x+(y-x)))).2∈(A.chart p).target at k
    simpa only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply,
      show x+(y-x)=y from by abel] using k
  refine ⟨⟨v,r,δ,a,rp,δp,ap,source,?_,?_⟩⟩
  · intro q Q y g
    have nr : f q∈R := fR Q
    have Y : y∈(A.chart p).target := by
      change (actualAxisRepack (actualFillingNativeADMRead p y)).2∈(A.chart p).target at nr
      simpa only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply] using nr
    obtain ⟨J,F⟩ := gFrame _ nr
    have tp : chartB g q.2=chartB (G (f q).1) (f q).2 := by
      ext u v
      simp only [chartB_eval,show g q.2=G (f q).1 (f q).2 from exactM q Q]
    have bil (u v : SpaceTimeModel) :
        chartB g q.2 u v=graphMinkowskiPair (J u) (J v) := by
      rw [tp]
      exact (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator
        (G (f q).1) (f q).2 u v (GT _ nr)).symm.trans (F u v)
    have fromRoom := room Q
    refine ⟨Y,exactM q Q,show (G₁ q.1 q.2).det<0 by rw [exactM q Q]; exact GD _ nr,
      ⟨J,bil⟩,?_,?_⟩
    · rw [tp]
      exact fromRoom.2.1
    · intro a b
      rw [show g q.2=G (f q).1 (f q).2 from exactM q Q]
      exact fromRoom.2.2 a b
  · intro i j
    exact ((GS i j).comp (jD.comp bD).contDiffOn fR).congr
      (fun q Q=>congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i j) (exactM q Q))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_true_old_filled_metric_constructs_its_own_centered_affine_regular_tube_on_the_same_orbit
