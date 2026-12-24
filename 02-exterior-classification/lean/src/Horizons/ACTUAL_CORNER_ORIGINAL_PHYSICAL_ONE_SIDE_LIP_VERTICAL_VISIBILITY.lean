import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_CLOSED_SAME_GAP_JET_VERTICAL_VISIBILITY
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_FRAME_GAP_CLOSURE_R3
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_AXIS_AND_TOP_FROM_HESSIAN
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_ONE_SIDE_EXACT_LIP_ROOM

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Every genuine original closed-horizon meeting point on the
actual exterior closure has a real positive-gradient exterior label
with a Lipschitz lip in its own common physical box. The lip, gap
and both sheet heights are for the original exterior throughout. -/
theorem ClassificationInput.actual_original_corner_one_true_exterior_side_lip_with_vertical_visibility
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hPlus : p ∈ H.HplusClosed) (hMinus : p ∈ H.HminusClosed) (hCl : p ∈ closure H.outside) :
    ∃ F : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel, ∃ R > (0:ℝ), ∃ d > (0:ℝ),
      ∃ Kp Kq C : NNReal, ∃ P Q : SpaceModel → ℝ,
      ∃ J : OriginalCornerFirstJet → OriginalCornerHessSlot, ContDiff ℝ ∞ J ∧ LipschitzWith Kp P ∧ LipschitzWith Kq Q ∧ P 0 = 0 ∧ Q 0 = 0 ∧
      MapsTo (fun y => extChartAt STModel p p+F y) (Ioo (-d) d ×ˢ ball (0:SpaceModel) R)
        (extChartAt STModel p).target ∧
      (∀ x ∈ ball (0:SpaceModel) R, 0 < (P-Q) x →
        ContDiffAt ℝ ∞ P x ∧ ContDiffAt ℝ ∞ Q x ∧
        ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ Q) x‖ ≤ C ∧
        (∀ b ∈ ({P,Q}:Set (SpaceModel → ℝ)), fderiv ℝ (fderiv ℝ b) x = J (x,b x,fderiv ℝ b x))) ∧
      (∀ y ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R,
        let Φ := (extChartAt STModel p).symm (extChartAt STModel p p+F y)
        (Φ ∈ H.outside ↔ Q y.2 < y.1 ∧ y.1 < P y.2) ∧
        (Φ ∈ H.HplusClosed ↔ y.1 = P y.2) ∧
        (Φ ∈ H.HminusClosed ↔ y.1 = Q y.2)) ∧
      (∀ x ∈ ball (0:SpaceModel) R,
        (P x,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R ∧
        (Q x,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R ∧
        ((Q x+P x)/2,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R) ∧
      (∀ t u x, (t,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R →
        (u,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R → t < u →
        TimelikePiece H.g H.timeDirection
          ((extChartAt STModel p).symm (extChartAt STModel p p+F (t,x)))
          ((extChartAt STModel p).symm (extChartAt STModel p p+F (u,x)))) ∧
      ∃ axis : SpaceModel, ‖axis‖ = 1 ∧ ∃ v > (0:ℝ), ∃ b > (0:ℝ), ∃ K : ℝ, ∃ κ > (0:ℝ), ∃ A : SpaceModel → ℝ,
        A 0 = 0 ∧
        (∀ y ∈ closedBall (0:SpaceModel) v, A y ∈ Ioo (-b) b ∧ (P-Q) (A y • axis+y) = 0 ∧
          ∀ t ∈ Ioo (-b) b,
            (0 < (P-Q) (t • axis+y) ∧ 0 < fderiv ℝ (P-Q) (t • axis+y) axis) ↔ A y < t) ∧
        (∀ y ∈ closedBall (0:SpaceModel) v, ∀ t ∈ Ioo (-b) b, A y < t →
          t • axis+y ∈ ball (0:SpaceModel) R ∧ κ ≤ fderiv ℝ (P-Q) (t • axis+y) axis) ∧
        ∀ y ∈ closedBall (0:SpaceModel) v, ∀ z ∈ closedBall (0:SpaceModel) v,
          |A y-A z| ≤ K*‖y-z‖ := by
  obtain ⟨F,R,hR,d,hd,K,L,C,P,Q,J,hJ,hP,hQ,hP₀,hQ₀,hChart,hRead,hHeights,hVert,hJet⟩ :=
    H.actual_original_closed_horizons_jet_law_with_original_vertical_visibility hPlus hMinus
  let B := Ioo (-d) d ×ˢ ball (0:SpaceModel) R
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_ball
  have hZ : (0:ℝ × SpaceModel) ∈ B := ⟨⟨neg_lt_zero.mpr hd,hd⟩,mem_ball_self hR⟩
  have hW := H.actual_corner_positive_gap_local_closure p hCl F B hB hZ hChart P Q
    (fun y hy => (hRead y hy).1) R hR
  have h₀ : (P-Q) 0 = 0 := by simp only [Pi.sub_apply,hP₀,hQ₀,sub_zero]
  have hS (x : SpaceModel) (hx : x ∈ ball (0:SpaceModel) R) (hpos : 0 < (P-Q) x) :
      ContDiffAt ℝ (1+1) P x ∧ ContDiffAt ℝ (1+1) Q x :=
    ⟨(hJet x hx hpos).1.of_le (by simp),(hJet x hx hpos).2.1.of_le (by simp)⟩
  obtain ⟨axis,hN,κ,hκ,r,hr,hrR,hLabel,ε,hε,η,hη,hTop⟩ :=
    horizon_corner_same_gap_original_axis_and_top_disks P Q R (C:ℝ) hR C.property C K L hP hQ h₀ hW hS
      (fun x hx hpos => (hJet x hx hpos).2.2.2.2.1)
      (fun x hx hpos => ⟨(hJet x hx hpos).2.2.1,(hJet x hx hpos).2.2.2.1⟩)
  have hSigned (x : SpaceModel) (hx : x ∈ ball (0:SpaceModel) r) (hpos : 0 < (P-Q) x) :
      ContDiffAt ℝ (1+1) (P-Q) x ∧
        (fderiv ℝ (P-Q) x axis ≤ -κ ∨ κ ≤ fderiv ℝ (P-Q) x axis) := by
    obtain ⟨cP,cQ⟩ := hS x (ball_subset_ball hrR hx) hpos
    exact ⟨cP.sub cQ,hLabel x hx hpos⟩
  obtain ⟨v,hv,b,hb,A,hA₀,hA,hRoom,hLip⟩ := horizon_corner_original_one_side_exact_Lipschitz_lip_with_room
    (P-Q) (K+L) (hP.sub hQ) h₀ axis hN κ r ε η hκ hr hε hη hSigned hTop
  refine ⟨F,R,hR,d,hd,K,L,C,P,Q,J,hJ,hP,hQ,hP₀,hQ₀,hChart,
    (fun x hx hp => ⟨(hJet x hx hp).1,(hJet x hx hp).2.1,(hJet x hx hp).2.2.1,
      (hJet x hx hp).2.2.2.1,(hJet x hx hp).2.2.2.2.2⟩),hRead,hHeights,hVert,axis,hN,v,hv,b,hb,((K+L:NNReal):ℝ)/κ,κ,hκ,A,hA₀,hA,?_,hLip⟩
  intro y hy t ht hta
  obtain ⟨hpos,hgrad⟩ := ((hA y hy).2.2 t ht).mpr hta
  have hmem := hRoom y hy t ht
  refine ⟨ball_subset_ball hrR hmem,?_⟩
  exact (hLabel _ hmem hpos).resolve_left (by linarith only [hgrad,hκ])

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_original_corner_one_true_exterior_side_lip_with_vertical_visibility
