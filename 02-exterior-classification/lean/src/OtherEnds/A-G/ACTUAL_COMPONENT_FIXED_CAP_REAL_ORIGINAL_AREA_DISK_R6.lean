import TOD6_OTHER_END_ACTUAL_COMPONENT_FIXED_CAP_ORIGINAL_PRESSURE_ROOT_ROOM_R5
import TOD6_OTHER_END_ACTUAL_RADIUS_ONE_DISK_SAME_MARKED_ANNULUS_R2
import TOD6_OTHER_END_ACTUAL_CENTERED_ROOT_LEFT_INVERSE_ORIGINAL_BOUNDARY_R5
import TOD6_OTHER_END_ACTUAL_SAME_ROOT_LIFT_INSIDE_ANNULUS
import TOD6_OTHER_END_ACTUAL_CENTERED_PROJECTED_ROOM_REBASE_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Real fixed-area disk estimate on the marked original component.
The only analytic inputs are the same intrinsic pressure function,
its continuity on the original closed carriers, and the fixed inward
axis price on that pressure cap. Every local inverse room is produced
from the actual ordinary or corner geometry. -/
theorem OriginalKIDEndContext.other_end_actual_fixed_cap_produces_original_area_disk_for_test_on_own_component
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (U : SpaceModel → SpaceModel)
    (x₀ : Q.raw.outside)
    (e : SpaceModel) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (he : E (0,1) = e)
    (π : SpaceModel →L[ℝ] LabelPlane) (hπ : ∀ z, π (E z) = z.1)
    (a b : ℝ) (ha : 0 < a)
    (p : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) → ℝ)
    (hp : ∀ u : SpaceModel, b < ‖u‖ → Q.selectedEnd.R₀ < ‖u‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι u → l.point ∉ Q.raw.outside →
      l ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} → ∃ d,
        OtherEndWrittenInwardPressureAt Q.selectedEnd.ι u d l.germ (fun z => (Q.endMetric z)⁻¹)
          U (p l))
    (r₂ C₂ : ℝ) (hC₂ : 0 < C₂)
    (hJets : ∀ x : SpaceModel, r₂ < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      ∀ D : OtherEndActualSignedCutRoom Q x l,
      let I := fun u => (Q.endMetric u)⁻¹
      ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I D.f U) x ∧
      ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I D.g U) x ∧
      (∀ w, fderiv ℝ D.f x w = 0 →
        |fderiv ℝ (otherEndWrittenInwardPairing I D.f U) x w| ≤ C₂*‖x‖^(-1-Q.selectedEnd.exponent)*‖w‖) ∧
      ∀ w, fderiv ℝ D.g x w = 0 →
        |fderiv ℝ (otherEndWrittenInwardPairing I D.g U) x w| ≤ C₂*‖x‖^(-1-Q.selectedEnd.exponent)*‖w‖)
    (hCont : ∀ r R : ℝ, b ≤ r → Q.selectedEnd.R₀ < r →
      ContinuousOn p (Q.raw.otherEndActualBoundaryCarrier Q.selectedEnd x₀ r R))
    (hCap : ∀ x : SpaceModel, b < ‖x‖ → ∀ l : OriginalExteriorSideGerm
        (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
      l ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} → a < p l →
      ∀ v, OtherEndExactWrittenSideUnitNormalAt Q.selectedEnd.ι x l.germ (Q.endMetric x) v →
        a/2 ≤ endMatrixPair (Q.endMetric x) e v) :
    ∃ R : ℝ, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
      l ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, k.point = q.val} → 2*a ≤ p l →
      ball (π x) 1 ⊆ π '' {v | b < ‖v‖ ∧ ∃ q ∈ Q.raw.cutComponent x₀, q.val = Q.selectedEnd.ι v} := by
  obtain ⟨R,hR,C,hC,hRoom⟩ := Q.other_end_actual_fixed_cap_pays_uniform_pressure_root_room_for_test x₀ U e E he (a/2) (a/2) b (by positivity) (by positivity) p hp r₂ C₂ hC₂ hJets
  let T := max R b+C+2
  refine ⟨T,?_⟩
  intro x hx l hX hO hCl hHigh
  let lo := ‖x‖-C-1
  let hi := ‖x‖+C+1
  let K := Q.raw.otherEndActualBoundaryCarrier Q.selectedEnd x₀ lo hi
  have hLoR : R < lo := by dsimp [T,lo] at *; linarith only [hx,le_max_left R b]
  have hLoB : b < lo := by dsimp [T,lo] at *; linarith only [hx,le_max_right R b]
  have hLo : Q.selectedEnd.R₀ < lo := hR.trans_lt hLoR
  apply Q.raw.other_end_actual_radius_one_disk_from_same_closed_marked_annulus
    Q.selectedEnd x₀ x l hX hCl hO π p a C b ha hC hHigh hLo (hCont lo hi hLoB.le hLo)
  intro G hG hRead
  let Z := {l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) |
    ∃ y : SpaceModel, Q.selectedEnd.R₀ < ‖y‖ ∧ l.point = Q.selectedEnd.ι y}
  have hK (q : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)) (hq : q ∈ K) :
      lo ≤ ‖G q‖ ∧ ‖G q‖ ≤ hi ∧ q.point = Q.selectedEnd.ι (G q) ∧ q.point ∉ Q.raw.outside ∧
      q ∈ closure {k | ∃ r ∈ Q.raw.cutComponent x₀, r.val = k.point} := by
    obtain ⟨y,hy,hY⟩ := hq.1.1
    have hZ : q ∈ Z := ⟨y,hLo.trans_le hy.1,hY.symm⟩
    obtain ⟨hYf,hEq⟩ := hRead q hZ
    have hGq : G q = y := congrArg Subtype.val (Q.selectedEnd.embedded.injective
      (a₁:=⟨G q,hYf⟩) (a₂:=⟨y,hLo.trans_le hy.1⟩) (hEq.symm.trans hY.symm))
    refine ⟨hGq.symm ▸ hy.1,hGq.symm ▸ hy.2,hEq,hq.2,?_⟩
    have hSets : {k : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) | ∃ r ∈ Q.raw.cutComponent x₀, k.point = r.val} =
        {k | ∃ r ∈ Q.raw.cutComponent x₀, r.val = k.point} := by
      ext k
      constructor <;> rintro ⟨r,hr,heq⟩ <;> exact ⟨r,hr,heq.symm⟩
    rw [←hSets]
    exact hq.1.2
  have hKZ : K ⊆ Z := fun q hq => ⟨G q,hLo.trans_le (hK q hq).1,(hK q hq).2.2.1⟩
  have hGet (q : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))
      (hq : q ∈ K) (hqp : a < p q) :
      Nonempty (OtherEndActualUniformPressureRootRoom Q x₀ (G q) q E C (a/2) b p) := by
    obtain ⟨hQ,_,hXq,hOut,hClos⟩ := hK q hq
    exact hRoom (G q) (hLoR.trans_le hQ) (hLoB.trans_le hQ) q hXq hOut hClos
      (hCap (G q) (hLoB.trans_le hQ) q hXq hOut hClos hqp)
  constructor
  · intro q hq hqp
    obtain ⟨D⟩ := hGet q hq hqp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hF,q',hQ',hX'⟩ := D.root 0 (mem_ball_self D.δ_pos)
    exact ⟨G q+E (0,D.τ/2),⟨hF,q',hQ',hX'⟩,by rw [map_add,hπ,add_zero]⟩
  · intro q hq hqp
    obtain ⟨D⟩ := hGet q hq hqp
    let x' := G q
    let U := ball (0:LabelPlane) D.δ
    let F (y : LabelPlane) := x'+E (y,max (D.s y) (D.t y))
    have hF0 : F 0 = x' := by
      have hAt := (D.root 0 (mem_ball_self D.δ_pos)).2.2.2.2.2.2.1
      have hQ := D.L_zero
      rw [hQ] at hAt
      have hFf : Q.selectedEnd.R₀ < ‖F 0‖ := by
        have hr := D.root 0 (mem_ball_self D.δ_pos)
        exact (D.whole 0 (mem_ball_self D.δ_pos) _ ⟨hr.1.1.trans_le (le_max_left _ _),
          max_lt hr.1.2 hr.2.1.2⟩).1
      exact congrArg Subtype.val (Q.selectedEnd.embedded.injective
        (a₁:=⟨F 0,hFf⟩) (a₂:=⟨G q,hLo.trans_le (hK q hq).1⟩)
        (hAt.symm.trans (hK q hq).2.2.1))
    have hG' (y : LabelPlane) (hy : y ∈ U) : G (D.L y) = F y := by
      obtain ⟨hs,ht,_,_,_,_,hY,_,_,_,_⟩ := D.root y hy
      have hFf := (D.whole y hy _ ⟨hs.1.trans_le (le_max_left _ _),max_lt hs.2 ht.2⟩).1
      obtain ⟨hLr,hLm⟩ := hRead (D.L y) ⟨F y,hFf,hY⟩
      exact congrArg Subtype.val (Q.selectedEnd.embedded.injective
        (a₁:=⟨G (D.L y),hLr⟩) (a₂:=⟨F y,hFf⟩) (hLm.symm.trans hY))
    have hFcont : ContinuousAt F 0 := by
      have hLip : LipschitzOnWith ⟨C,hC⟩ F U :=
        LipschitzOnWith.of_dist_le_mul (fun y hy z hz => D.coord_price y z hy hz)
      exact hLip.continuousOn.continuousAt (ball_mem_nhds 0 D.δ_pos)
    have hMark (k : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)) (hk : k ∈ K) :
        Q.selectedEnd.R₀ < ‖G k‖ ∧ k.point = Q.selectedEnd.ι (G k) ∧ k.point ∉ Q.raw.outside ∧
          k ∈ closure {l | ∃ t ∈ Q.raw.cutComponent x₀, t.val = l.point} :=
      ⟨hLo.trans_le (hK k hk).1,(hK k hk).2.2.1,(hK k hk).2.2.2⟩
    obtain ⟨W,hW,hBack⟩ := D.D.actual_centered_root_left_inverse_on_original_boundary
      x₀ K hq G (hG.mono hKZ) rfl hMark E π hπ D.δ D.τ D.δ_pos D.τ_pos D.s D.t D.L
      (fun y hy => by
        obtain ⟨hs,ht,hf,hg,hF,hG,_,_,_,_,_⟩ := D.root y hy
        exact ⟨hs,hf,ht,hg,hF,hG⟩)
      (fun y hy => ⟨(D.root y hy).2.2.2.2.2.2.1,(D.root y hy).2.2.2.2.2.2.2.1⟩)
      (fun y hy u hu => (D.whole y hy u hu).2.2.2)
    refine ⟨W,hW,?_⟩
    obtain ⟨V,hVo,hVq,A,hAV,hReadV,hBackV,hSizes,hIV⟩ := other_end_actual_centered_projected_room_rebases_without_price (π ∘ G) G p q K W
      D.δ C (a/2) D.δ_pos D.L D.L_cont
      (fun y hy => by rw [Function.comp_apply,hG' y hy]; change π (x'+E (y,_)) = _; rw [map_add,hπ]; rfl)
      (fun k hk h => (hBack k hk).2)
      (fun y z hy hz => by rw [hG' y hy,hG' z hz]; exact ⟨D.coord_price y z hy hz,D.pressure_price y z hy hz⟩)
      (lo < ‖G q‖ ∧ ‖G q‖ < hi)
      (fun h => Q.raw.other_end_actual_same_root_lift_is_in_annulus_when_center_is_interior
        Q.selectedEnd x₀ lo hi D.δ D.δ_pos F hFcont (hF0.symm ▸ h.1) (hF0.symm ▸ h.2) D.L
          (fun y hy => by
            obtain ⟨_,_,_,_,_,_,hP,_,ho,hCl',_⟩ := D.root y hy
            have heq : {k : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) | ∃ v ∈ Q.raw.cutComponent x₀, v.val = k.point} =
                {k | ∃ v ∈ Q.raw.cutComponent x₀, k.point = v.val} := by
              ext k
              constructor <;> rintro ⟨v,hv,he⟩ <;> exact ⟨v,hv,he.symm⟩
            rw [heq] at hCl'
            exact ⟨hP,hCl',ho⟩))

    exact ⟨V,hVo,hVq,A,hAV,hReadV,hBackV,hSizes,fun h1 h2 => hIV ⟨h1,h2⟩⟩
end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_fixed_cap_produces_original_area_disk_for_test_on_own_component
