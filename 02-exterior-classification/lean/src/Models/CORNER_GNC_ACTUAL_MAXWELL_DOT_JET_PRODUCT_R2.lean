import TOD2_CORNER_GNC_ACTUAL_TIME_ORDER_RING_R2
import TOD2_CORNER_GNC_ACTUAL_TOP_WORD_PRODUCT_LINEAR
import TOD2_CORNER_GNC_ACTUAL_ANGULAR_RICCI_TOP_TRANSPORT_R4

/-! Read the first potentially varying Taylor coefficient of
an actual product. The coefficient of D_v f is invisible only
when its order *plus the ordinary vanishing order of g* pays
the remainder. This distinction is used for the two null
Maxwell helicities, with a different budget for each. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def gncActualDotJet (n:ℕ) (f:SpaceTimeModel→ℝ) (x:SpaceTimeModel) : ℝ :=
  gncActualRealRadialWord n (gncActualTimePartial f) x

theorem gnc_actual_dot_jet_add
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (G:ContDiffOn ℝ ∞ g O)
    (n:ℕ) (x:SpaceTimeModel) (hx:x∈O) :
    gncActualDotJet n (fun z=>f z+g z) x=gncActualDotJet n f x+gncActualDotJet n g x := by
  have E : EqOn (gncActualTimePartial (fun z=>f z+g z))
      (fun z=>gncActualTimePartial f z+gncActualTimePartial g z) O := by
    intro z hz
    exact actual_written_partial_add f g z 0
      ((F.contDiffAt (o.mem_nhds hz)).differentiableAt (by simp))
      ((G.contDiffAt (o.mem_nhds hz)).differentiableAt (by simp))
  unfold gncActualDotJet
  exact (gnc_actual_radial_words_congr_on_open _ _ O o E n hx).trans
    (gnc_actual_real_radial_word_add _ _ O o
      (gnc_actual_smooth_partial_on_open _ O o F 0)
      (gnc_actual_smooth_partial_on_open _ O o G 0) n hx)

theorem gnc_actual_dot_jet_mul_first_varying
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (n p q:ℕ) (S:n<p+q)
    (F:gncActualTimeFlatOrder O p f) (G:gncActualTimeFlatOrder O n g)
    (B:gncRealSheetVanishBelow O g q)
    (x:SpaceTimeModel) (hx:x∈O) (x0:axisRead 1 x=0) :
    gncActualDotJet n (fun z=>f z*g z) x=f x*gncActualDotJet n g x := by
  let df := gncActualTimePartial f
  let dg := gncActualTimePartial g
  have Df : ContDiffOn ℝ ∞ df O := gnc_actual_smooth_partial_on_open _ O o F.1 0
  have Dg : ContDiffOn ℝ ∞ dg O := gnc_actual_smooth_partial_on_open _ O o G.1 0
  have E : EqOn (gncActualTimePartial (fun z=>f z*g z)) (fun z=>(f*dg) z+(df*g) z) O := by
    intro z hz
    have H := actual_written_partial_mul f g z 0
      ((F.1.contDiffAt (o.mem_nhds hz)).differentiableAt (by simp))
      ((G.1.contDiffAt (o.mem_nhds hz)).differentiableAt (by simp))
    change chartPartial (fun y=>f y*g y) z 0=f z*chartPartial g z 0+chartPartial f z 0*g z
    rw [H]
    ring
  have R := gnc_actual_real_sheet_taylor_orders_add_under_product df g O o p q Df G.1 F.2 B
  unfold gncActualDotJet
  calc
    _=gncActualRealRadialWord n (fun z=>(f*dg) z+(df*g) z) x :=
      gnc_actual_radial_words_congr_on_open _ _ O o E n hx
    _=gncActualRealRadialWord n (f*dg) x+gncActualRealRadialWord n (df*g) x :=
      gnc_actual_real_radial_word_add _ _ O o (F.1.mul Dg) (Df.mul G.1) n hx
    _=_ := by
      rw [R x hx x0 n S,add_zero,gnc_actual_radial_word_top_smooth_multiplier _ _ O o n F.1 Dg G.2 x hx x0]

theorem gnc_actual_sheet_zero_enters_first_ordinary_order
    (g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (B:∀ x∈O,axisRead 1 x=0→g x=0) :
    gncRealSheetVanishBelow O g 1 := by
  intro x hx x0 n hn
  obtain rfl : n=0 := Nat.lt_one_iff.mp hn
  exact B x hx x0

theorem gnc_actual_dot_jet_mul_stationary_screen
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (F:gncActualTimeFlatOrder O (n+1) f) (G:gncActualTimeFlatOrder O n g)
    (x:SpaceTimeModel) (hx:x∈O) (x0:axisRead 1 x=0) :
    gncActualDotJet n (fun z=>f z*g z) x=f x*gncActualDotJet n g x :=
  gnc_actual_dot_jet_mul_first_varying f g O o n (n+1) 0 (by omega) F G
    (fun _ _ _ k hk=>False.elim (Nat.not_lt_zero k hk)) x hx x0

theorem gnc_actual_dot_jet_mul_screen_with_null_trace
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (F:gncActualTimeFlatOrder O n f) (G:gncActualTimeFlatOrder O n g)
    (B:∀ x∈O,axisRead 1 x=0→g x=0)
    (x:SpaceTimeModel) (hx:x∈O) (x0:axisRead 1 x=0) :
    gncActualDotJet n (fun z=>f z*g z) x=f x*gncActualDotJet n g x :=
  gnc_actual_dot_jet_mul_first_varying f g O o n n 1 (by omega) F G
    (gnc_actual_sheet_zero_enters_first_ordinary_order _ _ B) x hx x0

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_dot_jet_mul_first_varying
#print axioms EMClassification.WedgeEdge.gnc_actual_dot_jet_mul_stationary_screen
#print axioms EMClassification.WedgeEdge.gnc_actual_dot_jet_mul_screen_with_null_trace
