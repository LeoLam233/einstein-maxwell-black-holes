import OriginalMaximalGaugeUnderTrueAmbientRechartR2
import C30RTod5GermLocalMetricConnectionR2
import integration_tod3.RestActualNativeSameClockNormal

namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.Recovery Tod3.RestHarmonic Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_true_regraph_germ_keeps_its_native_gauge
    (G:Cov2){j k n m:SpaceModel→SpaceTimeModel}{x:SpaceModel}
    (same:j=ᶠ[𝓝 x]k)(N:n x=m x):
    actualGraphImmersionMaximalGauge G j n x=actualGraphImmersionMaximalGauge G k m x:=by
  have f:fderiv ℝ j x=fderiv ℝ k x:=same.fderiv_eq
  have near : fderiv ℝ j=ᶠ[𝓝 x] fderiv ℝ k:=same.fderiv
  have d:fderiv ℝ (fderiv ℝ j) x=fderiv ℝ (fderiv ℝ k) x:=near.fderiv_eq
  have atx:=same.eq_of_nhds
  have h:actualGraphImmersionNativeH G j x=actualGraphImmersionNativeH G k x:=by
    ext i l
    unfold actualGraphImmersionNativeH immersionMetric
    rw [atx,f]
  have s:immersionSecond G j x=immersionSecond G k x:=by
    unfold immersionSecond
    rw [atx,f,d]
  have K:actualGraphImmersionNativeK G j n x=actualGraphImmersionNativeK G k m x:=by
    ext i l
    unfold actualGraphImmersionNativeK actualGraphImmersionNativeKField
    rw [atx,N,s]
  unfold actualGraphImmersionMaximalGauge
  rw [h,K]

/-- The regular finite-face graph (and the exact unscaled
corotating graph) is obtained by composing the old physical
immersion with its actual spatial recut and a genuine ambient
change of chart. Neither map is required to preserve the
original coordinate time. The target normal is the differential
of the same physical normal, not a second independent field. -/
theorem c30rTod5_the_true_time_mixing_ambient_regraph_transports_the_same_original_maximal_gauge
    (G G':Cov2)(F:SpaceTimeModel→SpaceTimeModel)(R:SpaceModel→SpaceModel)
    (j n j' n':SpaceModel→SpaceTimeModel)(x:SpaceModel)
    (O O':Set SpaceTimeModel)(Oo:IsOpen O)(Oo':IsOpen O')(X:j (R x)∈O)(X':F (j (R x))∈O')
    (gs:∀i l,ContDiffOn ℝ ∞ (fun y=>G y i l) O)
    (gt:∀i l,ContDiffOn ℝ ∞ (fun y=>G' y i l) O')
    (gd:∀y∈O,(G y).det≠0)(gdt:∀y∈O',(G' y).det≠0)
    (gy:∀y∈O,(G y).transpose=G y)(gyt:∀y∈O',(G' y).transpose=G' y)
    (iso:WrittenIsometryAt G G' F (j (R x)))
    (jc:ContDiffAt ℝ 2 j (R x))(rc:ContDiffAt ℝ 2 R x)
    (near:∀ᶠ y in 𝓝 x,DifferentiableAt ℝ R y ∧ DifferentiableAt ℝ j (R y) ∧
      DifferentiableAt ℝ F (j (R y)))
    (orth:∀v,chartB G (j (R x)) (n (R x)) (fderiv ℝ j (R x) v)=0)
    (Gram:(actualGraphImmersionNativeH G j (R x)).det≠0)
    (rk:(actualSpatialJacobian R x).det≠0)
    (same:j'=ᶠ[𝓝 x](F∘(j∘R)))
    (normal:n' x=fderiv ℝ F (j (R x)) (n (R x))):
    actualGraphImmersionMaximalGauge G' j' n' x=actualGraphImmersionMaximalGauge G j n (R x):=by
  let y:=j (R x)
  let J:=fderiv ℝ F y
  obtain ⟨h,_,C⟩:=c30rTod5_the_real_written_LeviCivita_and_spray_need_only_the_native_open_symmetric_metric G O Oo gs gd gy
  obtain ⟨h',_,C'⟩:=c30rTod5_the_real_written_LeviCivita_and_spray_need_only_the_native_open_symmetric_metric G' O' Oo' gt gdt gyt
  have sy:∀v w,chartB G' (F y) v w=chartB G' (F y) w v:=(C' _ X').symm
  have rk₄:Function.Injective J:=by
    intro u v e
    apply rest_mass_actual_written_metric_right_slot_nondegenerate G y u v (isUnit_iff_ne_zero.mpr (gd _ X))
    intro w
    calc
      _=chartB G' (F y) (J w) (J u):=(iso.pair w u).symm
      _=chartB G' (F y) (J w) (J v):=by rw [e]
      _=_:=iso.pair w v
  have onto:Function.Surjective J:=(LinearMap.injective_iff_surjective (f:=J.toLinearMap)).mp rk₄
  have conn:=writtenIsometry_connection_map iso (C _ X) (C' _ X') (h _ X).1 (gd _ X)
    (h' _ X').1 (gdt _ X') sy onto
      (fun u v z=>rest_mass_actual_written_metric_right_slot_nondegenerate G' (F y) u v
        (isUnit_iff_ne_zero.mpr (gdt _ X')) z)
  have input:ContDiffAt ℝ 2 (j∘R) x:=jc.comp x rc
  have knear:∀ᶠ z in 𝓝 x,DifferentiableAt ℝ (j∘R) z ∧ DifferentiableAt ℝ F ((j∘R) z):=
    near.mono (fun z ⟨r,j,f⟩=>⟨j.comp z r,f⟩)
  let n₀:=fun z=>fderiv ℝ F ((j∘R) z) ((n∘R) z)
  have jump:=kn_actual_the_actual_ambient_isometry_and_its_original_connection_transport_keep_the_same_induced_maximal_gauge_with_its_pushed_true_normal
    G G' (j∘R) (n∘R) F x input knear iso conn
  change actualGraphImmersionMaximalGauge G' (F∘(j∘R)) n₀ x=actualGraphImmersionMaximalGauge G (j∘R) (n∘R) x at jump
  exact (c30rTod5_true_regraph_germ_keeps_its_native_gauge G' same (show n' x=n₀ x from normal)).trans
    (jump.trans (actualGraph_same_true_maximal_condition_under_spatial_rechart G j n R x
      (C _ X) jc rc (near.mono (fun _ f=>⟨f.1,f.2.1⟩)) orth Gram rk))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_time_mixing_ambient_regraph_transports_the_same_original_maximal_gauge
