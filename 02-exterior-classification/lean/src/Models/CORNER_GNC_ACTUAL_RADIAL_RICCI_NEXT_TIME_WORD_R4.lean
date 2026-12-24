import TOD2_CORNER_GNC_ACTUAL_ANGULAR_RICCI_LINEAR_FROM_TRUE_G_R2
import TOD2_CORNER_GNC_ACTUAL_RICCI_TIME_VARIATION_R2
import TOD2_CORNER_GNC_ACTUAL_ANGULAR_RICCI_TOP_TRANSPORT_R4

/-! C30R radial curvature row after the angular Taylor gain.
At order m−1 only the genuine raw ∂r∂v Γ^r_{ri} can survive.
The Γ products and trace paid here are those of the same metric. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1000000 in
theorem gnc_actual_radial_Ricci_reads_next_time_word
    (g:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ) (x:SpaceTimeModel)
    (hx:x∈O) (xr:axisRead 1 x=0) (i:Ix4) (hi:i≠1)
    (F:∀a b:Ix4,ContDiffOn ℝ ∞ (fun z=>g z a b) O) (N:∀z∈O,(g z).det<0)
    (A:∀a b:Ix4,gncRealSheetVanishBelow O (fun z=>gncActualMetricTimeVariation g z a b) (n+2))
    (Q:∀b:Ix4,((g x)⁻¹) 1 b=if b=0 then 1 else 0) :
    gncActualRealRadialWord n (fun z=>chartPartial (fun y=>ricci g y 1 i) z 0) x=
      gncActualRealRadialWord (n+2) (fun z=>gncActualMetricTimeVariation g z 0 i) x/2 := by
  let G := fun (a b c:Ix4) (z:SpaceTimeModel)=>christoffel g z a b c
  let V := fun (a b c:Ix4) (z:SpaceTimeModel)=>gncOriginalConnectionDot g z a b c
  have Gs (a b c:Ix4) : ContDiffOn ℝ ∞ (G a b c) O :=
    gnc_actual_same_Christoffel_smooth_on g O o F N a b c
  have Vs (a b c:Ix4) : ContDiffOn ℝ ∞ (V a b c) O :=
    gnc_actual_smooth_partial_on_open _ O o (Gs a b c) 0
  have VF (a b c:Ix4) : gncRealSheetVanishBelow O (V a b c) (n+1) :=
    (gnc_actual_same_connection_first_surviving_word g O o F N (n+1) A a b c).1
  let rad := fun z:SpaceTimeModel=>chartPartial (V 1 1 i) z 1
  let tan := fun (k:Ix4) (z:SpaceTimeModel)=>if k=1 then 0 else chartPartial (V k 1 i) z k
  let tr := fun (k:Ix4) (z:SpaceTimeModel)=>chartPartial (V k 1 k) z i
  let Y := fun (k l:Ix4) (z:SpaceTimeModel)=>
    V k k l z*G l 1 i z+G k k l z*V l 1 i z-
      (V k i l z*G l 1 k z+G k i l z*V l 1 k z)
  have ys (k l:Ix4) : ContDiffOn ℝ ∞ (Y k l) O :=
    (((Vs k k l).mul (Gs l 1 i)).add ((Gs k k l).mul (Vs l 1 i))).sub
      (((Vs k i l).mul (Gs l 1 k)).add ((Gs k i l).mul (Vs l 1 k)))
  have AD (u v:SpaceTimeModel→ℝ) (U:ContDiffOn ℝ ∞ u O) (W:ContDiffOn ℝ ∞ v O)
      (a:gncRealSheetVanishBelow O u (n+1)) (b:gncRealSheetVanishBelow O v (n+1)) :
      gncRealSheetVanishBelow O (fun z=>u z+v z) (n+1) :=
    gnc_actual_real_sheet_add_filtration _ _ O o U W _ a b
  have SD (u v:SpaceTimeModel→ℝ) (U:ContDiffOn ℝ ∞ u O) (W:ContDiffOn ℝ ∞ v O)
      (a:gncRealSheetVanishBelow O u (n+1)) (b:gncRealSheetVanishBelow O v (n+1)) :
      gncRealSheetVanishBelow O (fun z=>u z-v z) (n+1) :=
    gnc_actual_real_sheet_sub_filtration _ _ O o U W _ a b
  have MP (u v:SpaceTimeModel→ℝ) (U:ContDiffOn ℝ ∞ u O) (W:ContDiffOn ℝ ∞ v O)
      (a:gncRealSheetVanishBelow O v (n+1)) :
      gncRealSheetVanishBelow O (fun z=>u z*v z) (n+1) :=
    gnc_actual_real_sheet_left_smooth_multiplier_filtration _ _ O o _ U W a
  have PM (u v:SpaceTimeModel→ℝ) (U:ContDiffOn ℝ ∞ u O) (W:ContDiffOn ℝ ∞ v O)
      (a:gncRealSheetVanishBelow O u (n+1)) :
      gncRealSheetVanishBelow O (fun z=>u z*v z) (n+1) := by
    simpa only [mul_comm] using MP v u W U a
  have yf (k l:Ix4) : gncRealSheetVanishBelow O (Y k l) (n+1) :=
    SD _ _ (((Vs k k l).mul (Gs l 1 i)).add ((Gs k k l).mul (Vs l 1 i)))
      (((Vs k i l).mul (Gs l 1 k)).add ((Gs k i l).mul (Vs l 1 k)))
      (AD _ _ ((Vs k k l).mul (Gs l 1 i)) ((Gs k k l).mul (Vs l 1 i))
        (PM _ _ (Vs k k l) (Gs l 1 i) (VF k k l)) (MP _ _ (Gs k k l) (Vs l 1 i) (VF l 1 i)))
      (AD _ _ ((Vs k i l).mul (Gs l 1 k)) ((Gs k i l).mul (Vs l 1 k))
        (PM _ _ (Vs k i l) (Gs l 1 k) (VF k i l)) (MP _ _ (Gs k i l) (Vs l 1 k) (VF l 1 k)))
  have ts (k:Ix4) : ContDiffOn ℝ ∞ (tan k) O := by
    by_cases h:k=1
    · simpa only [tan,h,ite_true] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceTimeModel=>(0:ℝ)) O)
    · simpa only [tan,h,ite_false] using gnc_actual_smooth_partial_on_open _ O o (Vs k 1 i) k
  have tf (k:Ix4) : gncRealSheetVanishBelow O (tan k) (n+1) := by
    by_cases h:k=1
    · simpa only [tan,h,ite_true] using gnc_actual_real_sheet_zero_has_every_order O (n+1)
    · simpa only [tan,h,ite_false] using
        gnc_actual_real_sheet_tangential_derivative_preserves_order _ O o (Vs k 1 i) (n+1) k h (VF k 1 i)
  have trs (k:Ix4) : ContDiffOn ℝ ∞ (tr k) O :=
    gnc_actual_smooth_partial_on_open _ O o (Vs k 1 k) i
  have trf (k:Ix4) : gncRealSheetVanishBelow O (tr k) (n+1) :=
    gnc_actual_real_sheet_tangential_derivative_preserves_order _ O o (Vs k 1 k) (n+1) i hi (VF k 1 k)
  let R := fun z=>∑ k:Ix4,(tan k z-tr k z+∑ l:Ix4,Y k l z)
  have W (k:Ix4) : ContDiffOn ℝ ∞ (fun z=>tan k z-tr k z+∑ l:Ix4,Y k l z) O :=
    ((ts k).sub (trs k)).add (ContDiffOn.sum (fun l _=>ys k l))
  have Rs : ContDiffOn ℝ ∞ R O := ContDiffOn.sum (fun k _=>W k)
  have RF : gncRealSheetVanishBelow O R (n+1) :=
    gnc_actual_real_sheet_finite_sum_filtration Finset.univ _ O o _ (fun k _=>W k)
      (fun k _=>AD _ _ ((ts k).sub (trs k)) (ContDiffOn.sum (fun l _=>ys k l))
        (SD _ _ (ts k) (trs k) (tf k) (trf k))
        (gnc_actual_real_sheet_finite_sum_filtration Finset.univ _ O o _ (fun l _=>ys k l) (fun l _=>yf k l)))
  have X : EqOn (fun z=>chartPartial (fun y=>ricci g y 1 i) z 0) (fun z=>rad z+R z) O := by
    intro z hz
    have E := gnc_actual_Ricci_time_derivative_keeps_all_slots g z 1 i (fun a b c=>
      ((Gs a b c).contDiffAt (o.mem_nhds hz)).of_le (by simp))
    change chartPartial (fun y=>ricci g y 1 i) z 0=
      ∑ k:Ix4, (chartPartial (V k 1 i) z k-tr k z+∑ l:Ix4,Y k l z) at E
    change chartPartial (fun y=>ricci g y 1 i) z 0=rad z+R z
    rw [E]
    unfold rad R
    simp only [Fin.sum_univ_four,tan,show (0:Ix4)≠1 by decide,show (2:Ix4)≠1 by decide,
      show (3:Ix4)≠1 by decide,ite_true,ite_false]
    ring
  have RX := gnc_actual_radial_words_congr_on_open _ _ O o X n hx
  have ra := gnc_actual_smooth_partial_on_open _ O o (Vs 1 1 i) 1
  change gncActualRealRadialWord n (fun z=>chartPartial (fun y=>ricci g y 1 i) z 0) x=
    gncActualRealRadialWord n (fun z=>rad z+R z) x at RX
  rw [RX,gnc_actual_real_radial_word_add rad R O o ra Rs n hx]
  change gncActualRealRadialWord n rad x+gncActualRealRadialWord n R x=_
  rw [RF x hx xr n (Nat.lt_succ_self _),add_zero]
  unfold rad
  rw [gnc_actual_radial_word_succ_eq_commuted_derivative,
    (gnc_actual_same_connection_first_surviving_word g O o F N (n+1) A 1 1 i).2 x hx xr]
  unfold gncSheetLeadingConnectionVariation
  simp_rw [Q]
  simp [hi]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_radial_Ricci_reads_next_time_word
