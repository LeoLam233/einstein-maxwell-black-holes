import integration_tod3.StationaryAngularThetaSource
import integration_tod3.StationaryRankPhysicalMaxwell
import integration_tod3.StationaryKillingFlat

/-! True exterior derivative of the moved Killing one-form.
The ratio f/D, not the Killing norm f itself, is differentiated.
No step divides by f or excludes the ergosurface. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter
open scoped Topology BigOperators
noncomputable section

def realExteriorChart (w : SpaceTimeModel→V4) : Cov2 :=
  fun x i j=>chartPartial (fun u=>w u j) x i-chartPartial (fun u=>w u i) x j

theorem actual_realEmb_chartPartial (f : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i : Ix)
    (hf : DifferentiableAt ℝ f x) :
    dSlot (fun y=>(f y:ℂ)) x i=(chartPartial f x i:ℂ) := by
  unfold dSlot chartPartial
  have H := Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  change HasFDerivAt (fun u=>(f u:ℂ)) _ x at H
  rw [H.fderiv]
  rfl

theorem actual_realEmb_exterior (w : SpaceTimeModel→V4) (x : SpaceTimeModel)
    (hw : ∀ i,DifferentiableAt ℝ (fun u=>w u i) x) (i j : Ix) :
    dOne (dChartOne (fun u=>realToComplexSlot (w u)) x) i j=(realExteriorChart w x i j:ℂ) := by
  unfold dOne dChartOne realToComplexSlot realExteriorChart
  rw [actual_realEmb_chartPartial _ x i (hw j),actual_realEmb_chartPartial _ x j (hw i),Complex.ofReal_sub]

theorem actual_movedKilling_exterior_read
    (g : Cov2) (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (P : SpaceTimeModel→Two) (i j : Ix)
    (hD : 0<D x)
    (germ : ∀ᶠ y in 𝓝 x,0<D y ∧ (∑ i,T y i*w y i)=1-D y)
    (hratio : DifferentiableAt ℝ (fun u=>stationaryNorm (g u) (T u)/D u) x)
    (hw : ∀ j,DifferentiableAt ℝ (fun u=>w u j) x)
    (hK : ∀ j,DifferentiableAt ℝ (fun u=>stationaryFlat (g u) (T u) j) x)
    (hDz : DifferentiableAt ℝ D x)
    (hDw : iTwo (realToComplexSlot (T x)) (dOne (dChartOne (fun u=>realToComplexSlot (w u)) x))=
      chartPotentialOne (fun u=>(D u:ℂ)) x)
    (hDt : iTwo (realToComplexSlot (T x))
      (dOne (dChartOne (fun u=>realToComplexSlot (stationaryFlat (g u) (T u))) x)) =
      chartPotentialOne (fun u=>(stationaryNorm (g u) (T u):ℂ)) x)
    (hRead : ∀ a b,(P x a b).re=realExteriorChart (fun u=>stationaryFlat (g u) (T u)) x a b-
      (stationaryNorm (g x) (T x)/D x)*realExteriorChart w x a b) :
    (rankUnscaledField T w D P x i j).re=
      realExteriorChart (fun u=>stationaryFlat (transformedPhysicalMetric T w D g u) (T u)) x i j := by
  let ratio : SpaceTimeModel→ℝ := fun u=>stationaryNorm (g u) (T u)/D u
  let t₀ : SpaceTimeModel→V4 := fun u=>stationaryFlat (g u) (T u)
  let W : SpaceTimeModel→One := fun u=>realToComplexSlot (w u)
  let K : SpaceTimeModel→One := fun u=>realToComplexSlot (t₀ u)
  let Q := dOne (dChartOne W x)
  let Kx := dOne (dChartOne K x)
  let Ω : Two := fun i j=>Kx i j-(ratio x:ℂ)*Q i j
  let y : SpaceTimeModel→V4 := fun u i=>t₀ u i-ratio u*w u i
  let T₀ := realToComplexSlot (T x)
  have ratiod : DifferentiableAt ℝ (fun u=>(ratio u:ℂ)) x :=
    (Complex.ofRealCLM.differentiableAt.comp x hratio)
  have Wd (i : Ix) : DifferentiableAt ℝ (fun u=>W u i) x :=
    Complex.ofRealCLM.differentiableAt.comp x (hw i)
  have Kd (i : Ix) : DifferentiableAt ℝ (fun u=>K u i) x :=
    Complex.ofRealCLM.differentiableAt.comp x (hK i)
  have divG : (fun u=>(stationaryNorm (g u) (T u):ℂ))=ᶠ[𝓝 x]
      (fun u=>(ratio u:ℂ)*(D u:ℂ)) := by
    filter_upwards [germ] with u hu
    rw [←Complex.ofReal_mul]
    unfold ratio
    rw [div_mul_cancel₀ _ hu.1.ne']
  have ΩT (b : Ix) :
      iTwo T₀ Ω b=(D x:ℂ)*chartPotentialOne (fun u=>(ratio u:ℂ)) x b :=
    actual_angular_theta_normalized_contraction (fun u=>(D u:ℂ))
      (fun u=>(stationaryNorm (g u) (T u):ℂ)) (fun u=>(ratio u:ℂ))
      Q Kx T₀ x (Complex.ofRealCLM.differentiableAt.comp x hDz) ratiod divG hDw hDt b
  have Ωs : skew Ω := by
    intro a b
    unfold Ω Kx Q dOne
    ring
  have E := actual_zeta_pull_of_real_angular_source (fun u=>(ratio u:ℂ)) W K T₀ x
    (D x:ℂ) Ω (Complex.ofReal_ne_zero.mpr hD.ne') Ωs ratiod Wd Kd (fun _ _=>rfl) ΩT i j
  have Y : zetaChart (fun u=>(ratio u:ℂ)) W K=(fun u=>realToComplexSlot (y u)) := by
    funext u b
    unfold zetaChart W K y realToComplexSlot
    rw [Complex.ofReal_sub,Complex.ofReal_mul]
  rw [Y,actual_realEmb_exterior y x (fun b=>(hK b).sub (hratio.mul (hw b)))] at E
  have EP : (pullActualTwo (rankAxis T₀ (W x) (D x:ℂ)) Ω i j).re=
      (rankUnscaledField T w D P x i j).re := by
    have hO (a b : Ix) : (Ω a b).re=(P x a b).re := by
      unfold Ω Kx Q W K
      rw [actual_realEmb_exterior t₀ x hK a b,actual_realEmb_exterior w x hw a b]
      rw [←Complex.ofReal_mul,←Complex.ofReal_sub]
      exact (hRead a b).symm
    have rank : rankAxis T₀ (W x) (D x:ℂ)=(fun a b=>(actualRankA (T x) (w x) (D x) a b:ℂ)) := by
      funext a b
      exact (actual_rank_complex_columns (T x) (w x) (D x) a b).symm
    unfold rankUnscaledField
    rw [rank]
    simp only [actual_rank_complex_as_real_Pull,hO]
  have eq (a : Ix) : (fun u=>stationaryFlat (transformedPhysicalMetric T w D g u) (T u) a)
      =ᶠ[𝓝 x] (fun u=>y u a) := by
    filter_upwards [germ] with u hu
    have H := actual_rank_Killing_flat (g u) (T u) (w u) (D u) hu.1.ne' hu.2
    change stationaryFlat (actualRankMetric (g u) (T u) (w u) (D u)) (T u) a=_
    rw [H]
    unfold y ratio t₀
    ring
  rw [←EP,←E]
  unfold realExteriorChart chartPartial
  rw [(eq i).fderiv_eq,(eq j).fderiv_eq]
  rfl

#print axioms actual_realEmb_exterior
#print axioms actual_movedKilling_exterior_read
end
end EMClassification.Tod3.StationaryTransform

