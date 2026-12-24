import TOD6_OTHER_END_ACTUAL_COMPONENT_FIXED_CAP_REAL_ORIGINAL_AREA_DISK_R6
import TOD6_OTHER_END_ACTUAL_INWARD_PRESSURE_CAP_AND_DISK_ASSEMBLY_R4
import TOD6_OTHER_END_ACTUAL_ORIGINAL_COMPONENT_FINITE_PROJECTED_AREA_COFINAL_R4
import TOD6_OTHER_END_ACTUAL_NATIVE_CUT_PAIR_UNIT_OP_BOUND
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff Matrix ENNReal
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace OriginalKIDEndContext
variable (Q : OriginalKIDEndContext (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)

/-- With original far signed rooms and the verified physical area
estimate, the same intrinsic pressure tends to zero from above on
the actual chosen cut component. The area disks are constructed by
the original maximum-root room, not an extra geometric assumption. -/
theorem other_end_actual_original_area_forces_intrinsic_pressure_small
    (x₀ : Q.raw.outside) (hx₀ : x₀ ∈ Q.raw.cutInExterior)
    (x : SpaceModel) (hx : Q.raw.R < ‖x‖)
    (r₀ t₀ : ℝ) (hDis : Disjoint (endTail Q.selectedEnd.ι r₀) (endTail Q.raw.selectedEnd.ι t₀))
    {R : ℝ} (hR : Q.raw.R < R) (hRt : t₀ < R)
    (hs : Q.raw.GoodSphere R) (hs' : Q.raw.horizonTimeReverse.GoodSphere R)
    (a₀ : ActualEndUnitSphere)
    (hB : IsCompact (range (Q.raw.actualSphereChart hR)))
    (hTail : ∀ q ∈ range (Q.raw.actualSphereChart hR), q.val ∈ endTail Q.raw.selectedEnd.ι Q.raw.R)
    (U : SpaceModel → SpaceModel) (u₀ : SpaceModel)
    (hLim : Tendsto U (comap (fun x : SpaceModel => ‖x‖) atTop) (𝓝 u₀))
    (P : X → ℝ) (b r₂ C₂ : ℝ) (hC₂ : 0 < C₂)
    (hp : ∀ x : SpaceModel, b < ‖x‖ → Q.selectedEnd.R₀ < ‖x‖ →
      ∀ l : X, l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
      l ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} → ∃ e,
        OtherEndWrittenInwardPressureAt Q.selectedEnd.ι x e l.germ (fun y => (Q.endMetric y)⁻¹) U (P l))
    (hJets : ∀ x : SpaceModel, r₂ < ‖x‖ → ∀ l : X,
      ∀ D : OtherEndActualSignedCutRoom Q x l,
      let I := fun y => (Q.endMetric y)⁻¹
      ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I D.f U) x ∧
      ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I D.g U) x ∧
      (∀ w, fderiv ℝ D.f x w = 0 →
        |fderiv ℝ (otherEndWrittenInwardPairing I D.f U) x w| ≤ C₂*‖x‖^(-1-Q.selectedEnd.exponent)*‖w‖) ∧
      ∀ w, fderiv ℝ D.g x w = 0 →
        |fderiv ℝ (otherEndWrittenInwardPairing I D.g U) x w| ≤ C₂*‖x‖^(-1-Q.selectedEnd.exponent)*‖w‖)
    (hCont : ∀ r R : ℝ, b ≤ r → Q.selectedEnd.R₀ < r →
      ContinuousOn P (Q.raw.otherEndActualBoundaryCarrier Q.selectedEnd x₀ r R))
    (a : ℝ) (ha : 0 < a) :
    ∃ B, ∀ x : SpaceModel, B < ‖x‖ → ∀ l : X,
      l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
      l ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} → P l < 2*a := by
  obtain ⟨R₁,hR₁,C,hC,hOp⟩ := Q.other_end_actual_native_cut_pair_all_far_unit_op_bound
  obtain ⟨R₂,_,_,_,hD⟩ := Q.other_end_actual_same_original_cut_joint_normal_price_inputs
  let S := max (max R₁ R₂) b
  let A := { z : SpaceModel × X | S < ‖z.1‖ ∧ z.2.point = Q.selectedEnd.ι z.1 ∧
    z.2.point ∉ Q.raw.outside ∧ z.2 ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} }
  let pos (l : A) := l.val.1
  let lab (l : A) := l.val.2
  let I := fun y => (Q.endMetric y)⁻¹
  let p (l : A) := P (lab l)
  let ν (l : A) := {v | OtherEndExactWrittenSideUnitNormalAt Q.selectedEnd.ι (pos l)
    (lab l).germ (Q.endMetric (pos l)) v}
  let h (l : A) := otherEndNativeCutPair (Q.endMetric (pos l))
  have hS (l : A) : S < ‖pos l‖ := l.property.1
  have hSb : b ≤ S := le_max_right _ _
  have hSR : Q.selectedEnd.R₀ ≤ S := hR₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  have h₁ (l : A) : R₁ < ‖pos l‖ := ((le_max_left R₁ R₂).trans (le_max_left _ _)).trans_lt (hS l)
  have h₂ (l : A) : R₂ < ‖pos l‖ := ((le_max_right R₁ R₂).trans (le_max_left _ _)).trans_lt (hS l)
  have hJ (l : A) : ContinuousAt Q.selectedEnd.ι (pos l) :=
    (Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
      (hSR.trans_lt (hS l)))).continuousAt
  have hPairs (l : A) : (ν l).Nonempty ∧
      ∀ v ∈ ν l, h l v v = 1 ∧ p l = h l (U (pos l)) v := by
    obtain ⟨e,he⟩ := hp (pos l) (hSb.trans_lt (hS l)) (hSR.trans_lt (hS l))
      (lab l) l.property.2.1 l.property.2.2.1 l.property.2.2.2
    obtain ⟨hDet,hFlo,_,_⟩ := hD (pos l) (h₂ l)
    have hData := other_end_actual_intrinsic_pressure_equals_all_own_unit_normal_pairings
      Q.selectedEnd.ι (pos l) e (lab l).germ (Q.endMetric (pos l)) I U (p l) (hJ l) hDet rfl
      (fun v hv => (show (0:ℝ) < (1/2)*‖v‖^2 by positivity).trans_le (hFlo v)) he
    exact ⟨hData.1,fun v hv => ⟨(other_end_actual_native_cut_pair_reads_same_matrix _ _ _).trans (hData.2 v hv).1,
      (hData.2 v hv).2.trans (other_end_actual_native_cut_pair_reads_same_matrix _ _ _).symm⟩⟩
  have hN₀ : ∀ᶠ x in comap (fun x : SpaceModel => ‖x‖) atTop,
      U x ∈ ball u₀ (a/(4*C)) := hLim (ball_mem_nhds _ (by positivity))
  rw [Filter.eventually_comap] at hN₀
  obtain ⟨Rg,hRg⟩ := eventually_atTop.mp hN₀
  let Ω (r : ℝ) := {y | r < ‖y‖ ∧ ∃ q ∈ Q.raw.cutComponent x₀, q.val = Q.selectedEnd.ι y}
  have hArea (e : SpaceModel) (he : e ≠ 0) (π : SpaceModel →L[ℝ] LabelPlane)
      (hπ : ∀ v, ‖π v‖ ≤ ‖v‖) (hKer : ∀ v, π v = 0 ↔ v ∈ ℝ ∙ e) :
      ∃ r : ℝ, volume (π '' Ω r) < (⊤ : ENNReal) := by
    have hπe := (hKer e).mpr (Submodule.mem_span_singleton_self e)
    let ℓ := innerSL ℝ e
    have hℓ : 0 < ℓ e := by
      change 0 < inner ℝ e e
      exact real_inner_self_pos.mpr he
    obtain ⟨r,_,hr⟩ := Q.raw.other_end_actual_original_component_has_finite_cartesian_projection
      x₀ hx₀ x hx Q.selectedEnd r₀ t₀ hDis π hπ e hπe ℓ hℓ hR hRt hs hs' a₀ hB hTail
    exact ⟨r,hr⟩
  have hDisk (e : SpaceModel) (_ : e ≠ 0)
      (hCap : ∀ l : A, Rg < ‖pos l‖ → a ≤ p l → ∀ v ∈ ν l, a/2 ≤ h l e v)
      (π : SpaceModel →L[ℝ] LabelPlane) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel)
      (hπ : ∀ z, π (E z) = z.1) (hE : E (0,1) = e) (r : ℝ) :
      ∃ d > 0, ∃ t : ℝ, ∀ l : A, t < ‖pos l‖ → 2*a ≤ p l → ball (π (pos l)) d ⊆ π '' Ω r := by
    let b' := max S (max b (max Rg r))
    have hb : b ≤ b' := (le_max_left _ _).trans (le_max_right _ _)
    have hRg' : Rg ≤ b' := ((le_max_left Rg r).trans (le_max_right b _)).trans (le_max_right _ _)
    have hr' : r ≤ b' := ((le_max_right Rg r).trans (le_max_right b _)).trans (le_max_right _ _)
    have hS' : S ≤ b' := le_max_left _ _
    obtain ⟨B,hDsc⟩ := Q.other_end_actual_fixed_cap_produces_original_area_disk_for_test_on_own_component
      U x₀ e E hE π hπ a b' ha P (fun u hu => hp u (hb.trans_lt hu))
      r₂ C₂ hC₂ hJets (fun v w hv => hCont v w (hb.trans hv)) (by
        intro u hu l hL hO hCl hHigh v hv
        let t : A := ⟨(u,l),hS'.trans_lt hu,hL,hO,hCl⟩
        exact (hCap t (hRg'.trans_lt hu) hHigh.le v hv).trans_eq
          (other_end_actual_native_cut_pair_reads_same_matrix _ _ _))
    refine ⟨1,zero_lt_one,max b' B,?_⟩
    intro l hl hp'
    have hSets : {k : X | ∃ t ∈ Q.raw.cutComponent x₀, t.val = k.point} =
        {k | ∃ t ∈ Q.raw.cutComponent x₀, k.point = t.val} := by
      ext k
      constructor <;> rintro ⟨t,ht,h⟩ <;> exact ⟨t,ht,h.symm⟩
    have hCl := l.property.2.2.2
    rw [hSets] at hCl
    exact (hDsc (pos l) ((le_max_right b' B).trans_lt hl) (lab l) l.property.2.1
      l.property.2.2.1 hCl hp').trans
      (image_mono (fun _ h => ⟨hr'.trans_lt h.1,h.2⟩))
  obtain ⟨B,hB'⟩ := other_end_actual_inward_pressure_cap_and_disk_assembly
    pos (U ∘ pos) u₀ ν h p a C ha hC (fun l => (hPairs l).1)
    (fun l v hv => ((hPairs l).2 v hv).2)
    (fun l w v hv => (hOp (pos l) (h₁ l)).2 v ((hPairs l).2 v hv).1 w)
    Rg (by
      intro l hl
      exact (show dist (U (pos l)) u₀ < a/(4*C) from hRg _ hl.le _ rfl).le)
    Ω hArea hDisk
  refine ⟨max S B,?_⟩
  intro y hy l hL ho hCl
  let q : A := ⟨(y,l),(le_max_left S B).trans_lt hy,hL,ho,hCl⟩
  exact hB' q ((le_max_right S B).trans_lt hy)

end OriginalKIDEndContext
end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_original_area_forces_intrinsic_pressure_small
