import integration_tod3.PairedFluxChartSquares
import Mathlib.Analysis.SpecificLimits.Basic

/-! C30R L4804–4815: the actual normal of each compact face and the
original distinguished outer end use different traces. Do not
insert any period cancellation in these statements. -/
namespace EMClassification.Tod3.PairedGeometry

open Filter
open scoped Topology

noncomputable section

def pairedNormalFlux (v₂ w₂ t EStar Z : ℝ) : ℝ :=
  2*max (v₂-w₂) (t*(v₂+w₂))*EStar-(v₂+w₂)*Z

theorem compact_face_normal_flux_exact (v t EStar Z : ℝ) (ht : t=0) (hZ : Z=0) :
    pairedNormalFlux (v^2) (v^2) t EStar Z = 0 := by
  simp [pairedNormalFlux,ht,hZ]

theorem one_sided_flux_first (v t EStar Z : ℝ) (ht : t≤1) :
    pairedNormalFlux (v^2) 0 t EStar Z = 2*v^2*(EStar-Z/2) := by
  unfold pairedNormalFlux
  rw [sub_zero,add_zero,max_eq_left (by nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg v)])]
  ring

theorem outer_flux_first_explicit {v₂ w₂ t EStar Z : ℝ}
    (vw : 9*w₂≤v₂) (hne : 0≤v₂+w₂) (ht : t≤4/5) :
    pairedNormalFlux v₂ w₂ t EStar Z =
      2*(v₂*(EStar-Z/2)-w₂*(EStar+Z/2)) := by
  have h := mul_le_mul_of_nonneg_right ht hne
  unfold pairedNormalFlux
  rw [max_eq_left (by linarith only [vw,h])]
  ring

/-- A growing test and its reflected correction remain on the
physical first branch uniformly. The filter may be the product of
large-radius and the whole compact angular cross-section. -/
theorem outer_flux_first_eventually {ι : Type*} {F : Filter ι} {v₂ w₂ t EStar Z : ι→ℝ}
    (hv : Tendsto v₂ F atTop) (hw : Tendsto w₂ F (𝓝 0))
    (nn : ∀ᶠ x in F,0≤v₂ x+w₂ x) (ht : ∀ᶠ x in F,t x≤4/5) :
    (fun x => pairedNormalFlux (v₂ x) (w₂ x) (t x) (EStar x) (Z x)) =ᶠ[F]
      fun x => 2*(v₂ x*(EStar x-Z x/2)-w₂ x*(EStar x+Z x/2)) := by
  have he : ∀ᶠ x in F,9≤v₂ x := hv (eventually_ge_atTop (9:ℝ))
  have hf : ∀ᶠ x in F,w₂ x<1 := hw (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [he,hf,nn,ht] with x xe xf xnn xt
  exact outer_flux_first_explicit (by linarith only [xe,xf]) xnn xt

#print axioms compact_face_normal_flux_exact
#print axioms one_sided_flux_first
#print axioms outer_flux_first_eventually

end
end EMClassification.Tod3.PairedGeometry
