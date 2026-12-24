import C30RTod5TheSameActualOldMaximalSectionRetainsItsMeasuredNormalAndGaugeInARegularTimeMixingSpacetimeRegraphR2
import C30RTod5TheTrueFixedPhysicalMetricNormalizationKeepsTheOriginalMaximalGraphWithItsSameNormalizedUnitNormalR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- The unadapted roof is exactly the original horizontal graph
written through its time shear. Its true pushed normal has the
same physical orientation and still has zero maximal gauge.
The remaining metric scale is a constant positive length change. -/
theorem c30rTod5_the_actual_time_shear_and_positive_length_scale_keep_the_same_formerly_adapted_maximal_roof_with_its_genuine_normal
    (G B:Cov2)(ψ:E→E)(v:V→ℝ)(n₀:V→E)
    (O:Set V)(W U:Set E)(Oo:IsOpen O)(Wo:IsOpen W)(Uo:IsOpen U)
    (sψ:ContDiffOn ℝ ∞ ψ W)(ψU:MapsTo ψ W U)
    (gs:∀i k,ContDiffOn ℝ ∞ (fun y=>G y i k) W)
    (bs:∀i k,ContDiffOn ℝ ∞ (fun y=>B y i k) U)
    (gd:∀y∈W,(G y).det≠0)(bd:∀y∈U,(B y).det≠0)
    (gSym:∀y∈W,(G y).transpose=G y)(bSym:∀y∈U,(B y).transpose=B y)
    (pull:EqOn G (actualCoordinatePull ψ B) W)
    (clock:∀z∈W,fderiv ℝ ψ z (eAxis 0)=eAxis 0)
    (ε:ℝ)(ep:0<ε):
    let j₀:=restTimeWrittenSlice (0:ℝ)
    let j:=actualGraphTiltedRepackImmersion v
    let H:=fun z:E=>ε⁻¹^2 • B z
    let n:=fun x:V=>ε • fderiv ℝ ψ (j₀ x) (n₀ x)
    MapsTo j₀ O W → EqOn j (ψ∘j₀) O → ContDiffOn ℝ ∞ n₀ O →
    (∀x∈O,
      chartB G (j₀ x) (n₀ x) (n₀ x)= -1 ∧
      (∀w,chartB G (j₀ x) (n₀ x) (fderiv ℝ j₀ x w)=0) ∧
      chartB G (j₀ x) (n₀ x) (eAxis 0)<0 ∧
      (actualGraphImmersionNativeH G j₀ x).det>0 ∧
      actualGraphImmersionMaximalGauge G j₀ n₀ x=0) →
    ContDiffOn ℝ ∞ n O ∧
    ∀x∈O,chartB H (j x) (n x) (n x)= -1 ∧
      (∀w,chartB H (j x) (n x) (fderiv ℝ j x w)=0) ∧
      actualGraphImmersionMaximalGauge H j n x=0 ∧
      chartB H (j x) (n x) (eAxis 0)<0:=by
  intro j₀ j H n toW same ns geom
  let N:=fun x:V=>fderiv ℝ ψ (j₀ x) (n₀ x)
  have jS:ContDiff ℝ ∞ j₀:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have Ds:ContDiffOn ℝ ∞ (fderiv ℝ ψ) W:=sψ.fderiv_of_isOpen Wo (m:=∞) (by simp)
  have Ns:ContDiffOn ℝ ∞ N O:=(Ds.comp jS.contDiffOn toW).clm_apply ns
  refine ⟨Ns.const_smul ε,?_⟩
  intro x X
  have Z:j₀ x∈W:=toW X
  have Y:ψ (j₀ x)∈U:=ψU Z
  have Y':j x∈U:=by rw [same X]; exact Y
  have sW:ContDiffAt ℝ ∞ ψ (j₀ x):=sψ.contDiffAt (Wo.mem_nhds Z)
  have j0s:ContDiffAt ℝ 2 j₀ x:=jS.contDiffAt.of_le (by simp)
  have iso:WrittenIsometryAt G B ψ (j₀ x):=by
    refine ⟨sW.of_le (by simp),?_⟩
    filter_upwards [Wo.eventually_mem Z] with z M
    intro a b
    have ds:DifferentiableAt ℝ ψ z:=(sψ.contDiffAt (Wo.mem_nhds M)).differentiableAt (by simp)
    have S:=rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots ψ B z ds a b
    change chartB B (ψ z) (fderiv ℝ ψ z a) (fderiv ℝ ψ z b)=chartB G z a b
    exact S.symm.trans (by simp only [chartB_eval,pull M])
  have event:j=ᶠ[𝓝 x](ψ∘j₀):=(Oo.eventually_mem X).mono (fun z Z=>same Z)
  have deriva(w:V):fderiv ℝ j x w=fderiv ℝ ψ (j₀ x) (fderiv ℝ j₀ x w):=by
    rw [event.fderiv_eq,fderiv_comp x (sW.differentiableAt (by simp)) (jS.contDiffAt.differentiableAt (by simp))]
    rfl
  have unit:chartB B (j x) (N x) (N x)= -1:=by
    rw [same X]
    exact (iso.pair (n₀ x) (n₀ x)).trans (geom x X).1
  have ort(w:V):chartB B (j x) (N x) (fderiv ℝ j x w)=0:=by
    rw [same X,deriva w]
    exact (iso.pair (n₀ x) (fderiv ℝ j₀ x w)).trans ((geom x X).2.1 w)
  have time:chartB B (j x) (N x) (eAxis 0)<0:=by
    rw [same X]
    calc
      _=chartB B (ψ (j₀ x)) (fderiv ℝ ψ (j₀ x) (n₀ x)) (fderiv ℝ ψ (j₀ x) (eAxis 0)):=by rw [clock (j₀ x) Z];rfl
      _=chartB G (j₀ x) (n₀ x) (eAxis 0):=iso.pair _ _
      _<0:=(geom x X).2.2.1
  have dId:(actualSpatialJacobian (id:V→V) x).det≠0:=by
    have I:actualSpatialJacobian (id:V→V) x=1:=by
      ext i l
      unfold actualSpatialJacobian
      rw [fderiv_id,actual_spatial_transfer_axis,ContinuousLinearMap.id_apply]
      change (if l=i then (1:ℝ) else 0)=_
      simp [Matrix.one_apply,eq_comm]
    rw [I,Matrix.det_one]
    exact one_ne_zero
  have reg:∀ᶠ y in 𝓝 x,DifferentiableAt ℝ (id:V→V) y ∧ DifferentiableAt ℝ j₀ (id y) ∧
      DifferentiableAt ℝ ψ (j₀ (id y)):=
    (Oo.eventually_mem X).mono (fun y Y=>⟨differentiableAt_id,jS.contDiffAt.differentiableAt (by simp),
      (sψ.contDiffAt (Wo.mem_nhds (toW Y))).differentiableAt (by simp)⟩)
  have Bmax:actualGraphImmersionMaximalGauge B j N x=0:=by
    have h:=c30rTod5_the_true_time_mixing_ambient_regraph_transports_the_same_original_maximal_gauge
      G B ψ id j₀ n₀ j N x W U Wo Uo Z Y gs bs gd bd gSym bSym iso j0s contDiffAt_id reg
      (geom x X).2.1 (geom x X).2.2.2.1.ne' dId event rfl
    exact h.trans (geom x X).2.2.2.2
  have hEq:actualGraphImmersionNativeH B j x=actualGraphImmersionNativeH G j₀ x:=by
    ext i k
    change chartB B (j x) (fderiv ℝ j x (endUnitAxis i)) (fderiv ℝ j x (endUnitAxis k))=_
    rw [same X,deriva (endUnitAxis i),deriva (endUnitAxis k)]
    exact iso.pair _ _
  have hDet:IsUnit (actualGraphImmersionNativeH B j x).det:=by
    rw [hEq]
    exact isUnit_iff_ne_zero.mpr (geom x X).2.2.2.1.ne'
  have jet:MetricJetAt B (j x):=
    fun i k=>((bs i k).contDiffAt (Uo.mem_nhds Y')).differentiableAt (by simp)
  have normalized:=c30rTod5_the_actual_annular_metric_normalization_preserves_its_original_maximal_gauge_and_unit_normal
    B j N x ε⁻¹ (inv_pos.mpr ep) (isUnit_iff_ne_zero.mpr (bd (j x) Y')) jet hDet
  have eq:(fun x:V=>ε⁻¹⁻¹ • N x)=n:=by funext t;rw [inv_inv]
  rw [eq] at normalized
  refine ⟨normalized.1.trans unit,fun w=>by rw [normalized.2.1 w,ort w,mul_zero],?_,?_⟩
  · rw [normalized.2.2,Bmax,mul_zero]
  · have b:chartB H (j x) (n x) (eAxis 0)=ε⁻¹*chartB B (j x) (N x) (eAxis 0):=by
      simp only [chartB_eval,H,n,N,Matrix.smul_apply,smul_eq_mul,PiLp.smul_apply,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun k _=>?_))
      field_simp [ep.ne'] <;> ring
    rw [b]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr ep) time

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_time_shear_and_positive_length_scale_keep_the_same_formerly_adapted_maximal_roof_with_its_genuine_normal
