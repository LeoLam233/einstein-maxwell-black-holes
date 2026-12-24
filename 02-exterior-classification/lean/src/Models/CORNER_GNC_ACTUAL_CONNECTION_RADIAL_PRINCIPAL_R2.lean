import TOD2_CORNER_GNC_ACTUAL_SHEET_FILTRATION_FINITE_SUM
import TOD2_CORNER_GNC_ACTUAL_LOWER_CONNECTION_TIME_VARIATION_R2

/-! Same physical Christoffel variation modulo order m. Only the
actual transverse derivative of P=∂v g can appear below order m. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryRicci
open EMClassification.KNConverse EMClassification.ConverseGlue
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def gncActualRadialLowerTerm (P:Cov2) (x:SpaceTimeModel) (b i j:Ix4) : ℝ :=
  (if i=1 then chartPartial (fun y=>P y b j) x 1 else 0)+
  (if j=1 then chartPartial (fun y=>P y b i) x 1 else 0)-
  (if b=1 then chartPartial (fun y=>P y i j) x 1 else 0)

def gncActualRadialConnectionPrincipal (g P:Cov2) (x:SpaceTimeModel) (a i j:Ix4) : ℝ :=
  ∑ b:Ix4,((g x)⁻¹) a b*gncActualRadialLowerTerm P x b i j

theorem gnc_actual_smooth_partial_on_open
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (j:Ix4) :
    ContDiffOn ℝ ∞ (fun z=>chartPartial f z j) O := by
  intro x hx
  exact (converse_actual_chart_partial_smooth f x (F.contDiffAt (o.mem_nhds hx)) j).contDiffWithinAt

theorem gnc_actual_radial_lower_remainder_filtration
    (P:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ)
    (F:∀ a b:Ix4,ContDiffOn ℝ ∞ (fun z=>P z a b) O)
    (A:∀ a b:Ix4,gncRealSheetVanishBelow O (fun z=>P z a b) m)
    (b i j:Ix4) :
    gncRealSheetVanishBelow O (fun z=>
      gncActualConnectionLowerTerm P z b i j-gncActualRadialLowerTerm P z b i j) m := by
  let d := fun (k c d:Ix4) (z:SpaceTimeModel)=>
    if k=1 then 0 else chartPartial (fun y=>P y c d) z k
  have D (k c e:Ix4) : ContDiffOn ℝ ∞ (d k c e) O := by
    by_cases K:k=1
    · simpa only [d,ite_eq_left K] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceTimeModel=>(0:ℝ)) O)
    · simpa only [d,ite_eq_right K] using gnc_actual_smooth_partial_on_open _ O o (F c e) k
  have V (k c e:Ix4) : gncRealSheetVanishBelow O (d k c e) m := by
    by_cases K:k=1
    · simpa only [d,ite_eq_left K] using gnc_actual_real_sheet_zero_has_every_order O m
    · simpa only [d,ite_eq_right K] using
        gnc_actual_real_sheet_tangential_derivative_preserves_order _ O o (F c e) m k K (A c e)
  have E : EqOn (fun z=>
      gncActualConnectionLowerTerm P z b i j-gncActualRadialLowerTerm P z b i j)
      (fun z=>d i b j z+d j b i z-d b i j z) O := by
    intro z _
    simp only [gncActualConnectionLowerTerm,gncActualRadialLowerTerm,d]
    split_ifs <;> subst_vars <;> ring
  exact gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o E m
    (gnc_actual_real_sheet_sub_filtration _ _ O o ((D i b j).add (D j b i)) (D b i j) m
      (gnc_actual_real_sheet_add_filtration _ _ O o (D i b j) (D j b i) m (V i b j) (V j b i))
      (V b i j))

theorem gnc_actual_original_connection_variation_has_only_radial_principal
    (g:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ)
    (F:∀ a b:Ix4,ContDiffOn ℝ ∞ (fun z=>g z a b) O)
    (neg:∀ x∈O,(g x).det<0)
    (A:∀ a b:Ix4,gncRealSheetVanishBelow O (fun z=>gncActualMetricTimeVariation g z a b) m)
    (a i j:Ix4) :
    gncRealSheetVanishBelow O (fun z=>2*gncOriginalConnectionDot g z a i j-
      gncActualRadialConnectionPrincipal g (gncActualMetricTimeVariation g) z a i j) m := by
  let P := gncActualMetricTimeVariation g
  let Q := fun z:SpaceTimeModel=>(g z)⁻¹
  let R := fun (b:Ix4) (z:SpaceTimeModel)=>gncActualConnectionLowerTerm P z b i j-
    gncActualRadialLowerTerm P z b i j
  have Pf (c d:Ix4) : ContDiffOn ℝ ∞ (fun z=>P z c d) O :=
    gnc_actual_smooth_partial_on_open _ O o (F c d) 0
  have Qf (c d:Ix4) : ContDiffOn ℝ ∞ (fun z=>Q z c d) O := by
    intro x hx
    exact (converse_actual_full_matrix_inverse_smooth g x
      (fun a b=> (F a b).contDiffAt (o.mem_nhds hx))
      (isUnit_iff_ne_zero.mpr (neg x hx).ne) c d).contDiffWithinAt
  have lower_f (V:Cov2) (T:∀ c d:Ix4,ContDiffOn ℝ ∞ (fun z=>V z c d) O) (b:Ix4) :
      ContDiffOn ℝ ∞ (fun z=>gncActualConnectionLowerTerm V z b i j) O :=
    ((gnc_actual_smooth_partial_on_open _ O o (T b j) i).add
      (gnc_actual_smooth_partial_on_open _ O o (T b i) j)).sub
      (gnc_actual_smooth_partial_on_open _ O o (T i j) b)
  have X (a b k:Ix4) :
      ContDiffOn ℝ ∞ (fun z=>if k=1 then chartPartial (fun y=>P y a b) z 1 else 0) O := by
    by_cases K:k=1
    · simpa only [ite_eq_left K] using gnc_actual_smooth_partial_on_open _ O o (Pf a b) 1
    · simp only [ite_eq_right K]
      exact contDiffOn_const
  have Rf (b:Ix4) : ContDiffOn ℝ ∞ (R b) O :=
    (lower_f P Pf b).sub (((X b j i).add (X b i j)).sub (X i j b))
  have RV (b:Ix4) : gncRealSheetVanishBelow O (R b) m :=
    gnc_actual_radial_lower_remainder_filtration P O o m Pf A b i j
  have mult (f h:SpaceTimeModel→ℝ) (S:ContDiffOn ℝ ∞ f O)
      (T:ContDiffOn ℝ ∞ h O) (H:gncRealSheetVanishBelow O h m) :
      gncRealSheetVanishBelow O (fun z=>f z*h z) m :=
    gnc_actual_real_sheet_left_smooth_multiplier_filtration f h O o m S T H
  have PQf (b:Ix4) : ContDiffOn ℝ ∞ (fun z=>(Q z*P z*Q z) a b) O := by
    simp only [Matrix.mul_apply]
    apply ContDiffOn.sum
    intro c _
    apply ContDiffOn.mul _ (Qf c b)
    apply ContDiffOn.sum
    intro d _
    exact (Qf a d).mul (Pf d c)
  have PQV (b:Ix4) : gncRealSheetVanishBelow O (fun z=>(Q z*P z*Q z) a b) m := by
    simp only [Matrix.mul_apply]
    apply gnc_actual_real_sheet_finite_sum_filtration Finset.univ _ O o m
    · intro c _
      apply ContDiffOn.mul _ (Qf c b)
      apply ContDiffOn.sum
      intro d _
      exact (Qf a d).mul (Pf d c)
    · intro c _
      let f : SpaceTimeModel→ℝ := fun z=>∑ d:Ix4,Q z a d*P z d c
      have A1 : ContDiffOn ℝ ∞ f O := ContDiffOn.sum fun d _=>(Qf a d).mul (Pf d c)
      have A2 : gncRealSheetVanishBelow O f m :=
        gnc_actual_real_sheet_finite_sum_filtration Finset.univ _ O o m
          (fun d _=>(Qf a d).mul (Pf d c))
          (fun d _=>mult _ _ (Qf a d) (Pf d c) (A d c))
      apply gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o _ m
        (mult _ _ (Qf c b) A1 A2)
      intro z _
      exact mul_comm _ _
  let W := fun (b:Ix4) (z:SpaceTimeModel)=>
    ((-1)*gncActualConnectionLowerTerm g z b i j)*((Q z*P z*Q z) a b)+Q z a b*R b z
  have Wf (b:Ix4) : ContDiffOn ℝ ∞ (W b) O :=
    ((contDiffOn_const.mul (lower_f g F b)).mul (PQf b)).add ((Qf a b).mul (Rf b))
  have WV (b:Ix4) : gncRealSheetVanishBelow O (W b) m :=
    gnc_actual_real_sheet_add_filtration _ _ O o
      ((contDiffOn_const.mul (lower_f g F b)).mul (PQf b))
      ((Qf a b).mul (Rf b)) m
      (mult _ _ (contDiffOn_const.mul (lower_f g F b)) (PQf b) (PQV b))
      (mult _ _ (Qf a b) (Rf b) (RV b))
  apply gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o _ m
    (gnc_actual_real_sheet_finite_sum_filtration Finset.univ W O o m (fun b _=>Wf b) (fun b _=>WV b))
  intro z hz
  change 2*gncOriginalConnectionDot g z a i j-
    (∑ b:Ix4,Q z a b*gncActualRadialLowerTerm P z b i j)=∑ b:Ix4,W b z
  rw [gnc_actual_original_connection_time_variation_exact g z (neg z hz)
    (fun c d=>(F c d).contDiffAt (o.mem_nhds hz)) a i j,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  change -(Q z*P z*Q z) a b*gncActualConnectionLowerTerm g z b i j+
    Q z a b*gncActualConnectionLowerTerm P z b i j-
      Q z a b*gncActualRadialLowerTerm P z b i j=W b z
  unfold W R
  ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_radial_lower_remainder_filtration
#print axioms EMClassification.WedgeEdge.gnc_actual_original_connection_variation_has_only_radial_principal