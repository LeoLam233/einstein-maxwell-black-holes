import TOD2_CORNER_GNC_ACTUAL_CHRISTOFFEL_TOP_SUPPORT_FROM_SAME_G
import TOD2_CORNER_GNC_ACTUAL_RICCI_TAYLOR_PRODUCT_REMOVAL_R4

/-! The genuine angular Ricci quadratic variation vanishes at
order m−1 for the original GNC metric. The real g and ∂v g
produce all exceptional Christoffel support automatically. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_angular_ricci_products_vanish_from_same_metric
    (f h2 h3 g22 g23 g33:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (x:SpaceTimeModel) (hx:x∈O) (xr:axisRead 1 x=0)
    (S:gncScreenDet (g22 x) (g23 x) (g33 x)≠0) (n:ℕ) (i j:Ix4)
    (hi:gncScreenSlot i) (hj:gncScreenSlot j)
    (F:∀ a b:Ix4,ContDiffOn ℝ ∞
      (fun z=>gncActualRadialMetric f h2 h3 g22 g23 g33 z a b) O)
    (N:∀z∈O,(gncActualRadialMetric f h2 h3 g22 g23 g33 z).det<0)
    (A:∀ a b:Ix4,gncRealSheetVanishBelow O (fun z=>gncActualMetricTimeVariation
      (gncActualRadialMetric f h2 h3 g22 g23 g33) z a b) (n+1))
    (B:∀a b:Ix4,(a=0∨a=1∨b=0∨b=1)→gncRealSheetVanishBelow O
      (fun z=>gncActualMetricTimeVariation (gncActualRadialMetric f h2 h3 g22 g23 g33) z a b) (n+2))
    (radial:∀ a b:Ix4,gncScreenSlot a→gncScreenSlot b→
      christoffel (gncActualRadialMetric f h2 h3 g22 g23 g33) x 1 a b=0)
    (mixed:∀ a b:Ix4,gncScreenSlot a→gncScreenSlot b→
      christoffel (gncActualRadialMetric f h2 h3 g22 g23 g33) x a b 0=0)
    (trace:(∑ a:Ix4,christoffel (gncActualRadialMetric f h2 h3 g22 g23 g33) x a a 0)=0) :
    gncActualTaylorReal n (fun r=>
      gncAngularRemainingProducts (gncActualRadialMetric f h2 h3 g22 g23 g33)
        (gncRadialAffine x r) i j)=0 := by
  let g := gncActualRadialMetric f h2 h3 g22 g23 g33
  let G := fun (a b c:Ix4) (r:ℝ)=>christoffel g (gncRadialAffine x r) a b c
  let P := fun (a b c:Ix4) (r:ℝ)=>gncOriginalConnectionDot g (gncRadialAffine x r) a b c
  let D : GMat := Matrix.of (fun a b=>gncActualRealRadialWord (n+1)
    (fun z=>gncActualMetricTimeVariation g z a b) x)
  have Q := gnc_actual_sheet_inverse_reads_null_time_and_radial f h2 h3 g22 g23 g33 x xr S
  have low (a b c:Ix4) := gnc_actual_same_connection_first_surviving_word g O o F N n A a b c
  have Gs (a b c:Ix4) := gnc_actual_same_Christoffel_smooth_on g O o F N a b c
  have Ps (a b c:Ix4) : ContDiffOn ℝ ∞ (fun z=>gncOriginalConnectionDot g z a b c) O :=
    gnc_actual_smooth_partial_on_open _ O o (Gs a b c) 0
  have GD (a b c:Ix4) : ContDiffAt ℝ n (G a b c) 0 :=
    (gnc_actual_radial_profile_smoothAt _ O o (Gs a b c) x hx).of_le (by simp)
  have PD (a b c:Ix4) : ContDiffAt ℝ n (P a b c) 0 :=
    (gnc_actual_radial_profile_smoothAt _ O o (Ps a b c) x hx).of_le (by simp)
  have lower (a b c:Ix4) (k:ℕ) (hk:k<n) : iteratedDeriv k (P a b c) 0=0 := by
    unfold P
    rw [gnc_actual_radial_profile_reads_actual_sheet_word _ O o (Ps a b c) x hx]
    exact (low a b c).1 x hx xr k hk
  have Dz (a b:Ix4) (hb:a=0∨a=1∨b=0∨b=1) : D a b=0 :=
    B a b hb x hx xr (n+1) (Nat.lt_succ_self _)
  have support (a b c:Ix4) (K:¬gncPossibleExceptionalVariation a b c) :
      gncActualTaylorReal n (P a b c)=0 := by
    unfold gncActualTaylorReal P
    rw [gnc_actual_radial_profile_reads_actual_sheet_word _ O o (Ps a b c) x hx,(low a b c).2 x hx xr]
    have T := gnc_sheet_leading_connection_variation_support ((g x)⁻¹) D Q.1 Q.2.1 Q.2.2.1 Q.2.2.2
      (fun k=>Dz 0 k (Or.inl rfl)) (fun k=>Dz 1 k (Or.inr (Or.inl rfl)))
      (fun k=>Dz k 0 (Or.inr (Or.inr (Or.inl rfl)))) (fun k=>Dz k 1 (Or.inr (Or.inr (Or.inr rfl))))
      a b c K
    rw [T,zero_div]
  have read (a b c:Ix4) : G a b c 0=christoffel g x a b c := by simp [G,gncRadialAffine]
  have W := gnc_true_angular_Ricci_Taylor_products_vanish n G P i j hi hj GD PD lower support
    (fun a b ha hb=>(read 1 a b).trans (radial a b ha hb))
    (fun a b ha hb=>(read a b 0).trans (mixed a b ha hb))
    (by simpa only [read] using trace)
  exact W

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_angular_ricci_products_vanish_from_same_metric