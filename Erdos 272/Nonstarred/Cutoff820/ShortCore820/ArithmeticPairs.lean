import Nonstarred.Cutoff820.ShortCore820.ArithmeticCertificateSyntax

namespace Erdos272.Nonstarred.Cutoff820.WindowArithmetic

open WindowCertificate

core_total_certificate pair820 820 820 2 0
core_total_certificate pair821 821 821 2 0
core_total_certificate pair822 822 822 2 0
core_total_certificate pair823 824 823 2 0
core_total_certificate pair825 826 825 2 0
core_total_certificate pair827 828 827 2 0
core_total_certificate pair829 830 829 2 0
core_total_certificate pair831 832 831 2 0
core_total_certificate pair833 834 833 2 0
core_total_certificate pair835 836 835 2 0
core_total_certificate pair837 838 837 2 0
core_total_certificate pair839 840 839 2 0
core_total_certificate pair841 842 841 2 0
core_total_certificate pair843 844 843 2 0
core_total_certificate pair845 846 845 2 0
core_total_certificate pair847 848 847 2 0
core_total_certificate pair849 851 849 2 0
core_total_certificate pair852 854 852 2 0
core_total_certificate pair855 858 855 2 0
core_total_certificate pair859 862 859 2 0
core_total_certificate pair863 866 863 2 0
core_total_certificate pair867 870 867 2 0
core_total_certificate pair871 875 871 2 0
core_total_certificate pair876 879 876 2 0
core_total_certificate pair880 884 880 2 0
core_total_certificate pair885 889 885 2 0
core_total_certificate pair890 894 890 2 0
core_total_certificate pair895 900 895 2 0
core_total_certificate pair901 906 901 2 0
core_total_certificate pair907 913 907 2 0
core_total_certificate pair914 920 914 2 0
core_total_certificate pair921 927 921 2 0
core_total_certificate pair928 935 928 2 0
core_total_certificate pair936 944 936 2 0
core_total_certificate pair945 953 945 2 0
core_total_certificate pair954 963 954 2 0
core_total_certificate pair964 973 964 2 0
core_total_certificate pair974 984 974 2 0
core_total_certificate pair985 996 985 2 0
core_total_certificate pair997 1009 997 2 0
core_total_certificate pair1010 1022 1010 2 0
core_total_certificate pair1023 1036 1023 2 0
core_total_certificate pair1037 1052 1037 2 0
core_total_certificate pair1053 1068 1053 2 0
core_total_certificate pair1069 1086 1069 2 0
core_total_certificate pair1087 1105 1087 2 0
core_total_certificate pair1106 1125 1106 2 0
core_total_certificate pair1126 1147 1126 2 0
core_total_certificate pair1148 1170 1148 2 0
core_total_certificate pair1171 1195 1171 2 0
core_total_certificate pair1196 1221 1196 2 0
core_total_certificate pair1222 1250 1222 2 0
core_total_certificate pair1251 1280 1251 2 0
core_total_certificate pair1281 1313 1281 2 0
core_total_certificate pair1314 1348 1314 2 0
core_total_certificate pair1349 1349 1349 2 0

theorem pairCoreGroups_checked : pairCoreGroups.all (fun g => Nat.ble (total g.2 2)
    (g.1*(g.1-1)/2+1+g.1^2/0)) = true := by
  simp only [pairCoreGroups,List.all_cons,List.all_nil,Bool.and_eq_true_iff]
  and_intros
  · exact pair820
  · exact pair821
  · exact pair822
  · exact pair823
  · exact pair825
  · exact pair827
  · exact pair829
  · exact pair831
  · exact pair833
  · exact pair835
  · exact pair837
  · exact pair839
  · exact pair841
  · exact pair843
  · exact pair845
  · exact pair847
  · exact pair849
  · exact pair852
  · exact pair855
  · exact pair859
  · exact pair863
  · exact pair867
  · exact pair871
  · exact pair876
  · exact pair880
  · exact pair885
  · exact pair890
  · exact pair895
  · exact pair901
  · exact pair907
  · exact pair914
  · exact pair921
  · exact pair928
  · exact pair936
  · exact pair945
  · exact pair954
  · exact pair964
  · exact pair974
  · exact pair985
  · exact pair997
  · exact pair1010
  · exact pair1023
  · exact pair1037
  · exact pair1053
  · exact pair1069
  · exact pair1087
  · exact pair1106
  · exact pair1126
  · exact pair1148
  · exact pair1171
  · exact pair1196
  · exact pair1222
  · exact pair1251
  · exact pair1281
  · exact pair1314
  · exact pair1349
  all_goals rfl

#print axioms pairCoreGroups_checked

end Erdos272.Nonstarred.Cutoff820.WindowArithmetic
