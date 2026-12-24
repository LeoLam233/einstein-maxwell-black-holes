import TOD2_NORM_RADIAL_GRAPH_COHERENCE_R2
import TOD2_NORM_TRUE_RADIAL_UNIQUENESS_R3
import TOD2_NORM_ACTUAL_SATURATED_HEIGHT_PHASE_R2

/-! The truncation is a scalar function of the physical planar
position t*x. Consequently radial reparametrization preserves
the actual chosen Picard problem, before removing the truncation. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4350
set_option maxHeartbeats 2500000
local notation "X" => NormPlane

def normClippedPhysicalPlanarQ (q : SpaceModel→Fin 2→ℝ) (Z : ℝ) (x : X) (z : ℝ) : X :=
  let p := normOriginalPlanarPhysicalPoint x
    (Z+normSmoothScaledHeight (normTransverseRadius Z x) (z-Z))
  (q p 0,q p 1)

theorem norm_clipped_true_radial_phase_exact
    (q : SpaceModel→Fin 2→ℝ) (Z : ℝ) (x : X) (t y : ℝ) :
    polarHeightField (normClippedPhysicalPlanarQ q Z) Z x t y=
      normOriginalSaturatedHeightActual q Z (t,(x,y)) := by
  unfold polarHeightField normClippedPhysicalPlanarQ normOriginalSaturatedHeightActual normOriginalHeightPhasePoint
  rw [add_sub_cancel_left]

theorem norm_original_true_radial_path_unique_from_actual_phase
    (F : HeightPhase→ℝ) (reg : Continuous F)
    (q : X→ℝ→X) (Z : ℝ)
    (agree : ∀x t y,polarHeightField q Z x t y=F (t,(x,y)))
    (L : X→HeightPath) (nonnegL : ∀x t,0≤L x t)
    (small : ∀x,(∫s in (0:ℝ)..1,L x (ParallelIVP.clamp s))≤1/2)
    (diff : ∀(x:X) (t:Time) (a b:ℝ),‖F (t.val,(x,a))-F (t.val,(x,b))‖≤L x t*‖a-b‖)
    (Y : X→ℝ→ℝ) (Yh : ∀x,TrueRadialHeightPath q Z x (Y x)) :
    ∀x:X, HasDerivAt (fun s:ℝ=>Y (s • x) 1) (F (1,(x,Y x 1))) 1 := by
  have uni (x:X) (A B:ℝ→ℝ) (a:TrueRadialHeightPath q Z x A)
      (b:TrueRadialHeightPath q Z x B) : A 1=B 1 := by
    let F₀ := fun u:Time×ℝ=>F (u.1.val,(x,u.2))
    have r : Continuous F₀ := reg.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
    have Ac : Continuous (fun t:Time=>A t.val) := continuous_iff_continuousAt.mpr
      (fun t=>(a.2 t.val t.property).continuousAt.comp continuous_subtype_val.continuousAt)
    have Bc : Continuous (fun t:Time=>B t.val) := continuous_iff_continuousAt.mpr
      (fun t=>(b.2 t.val t.property).continuousAt.comp continuous_subtype_val.continuousAt)
    let J : HeightPath := ⟨fun t=>max |A t.val| |B t.val|,Ac.abs.max Bc.abs⟩
    have zer (t:Time) : 0≤J t := (abs_nonneg _).trans (le_max_left _ _)
    have dA (t:Time) : HasDerivAt A (F₀ (t,A t.val)) t.val := by
      rw [show F₀ (t,A t.val)=F (t.val,(x,A t.val)) from rfl,←agree]
      exact a.2 t.val t.2
    have dB (t:Time) : HasDerivAt B (F₀ (t,B t.val)) t.val := by
      rw [show F₀ (t,B t.val)=F (t.val,(x,B t.val)) from rfl,←agree]
      exact b.2 t.val t.2
    exact true_height_two_paths_inside_same_strip F₀ J (L x) zer (nonnegL x)
      r.continuousOn (small x) (fun t a' b' _ _=>diff x t a' b') A B a.1 b.1
      (fun _=>le_max_left _ _) (fun _=>le_max_right _ _) dA dB ⟨1,by norm_num⟩
  intro x
  rw [←agree]
  exact true_height_endpoint_radial_derivative q Z Y Yh uni x

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.norm_clipped_true_radial_phase_exact
#print axioms EMClassification.RadialLiftIVP.norm_original_true_radial_path_unique_from_actual_phase
