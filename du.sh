IN=$1
OUT=$2

find $IN -type f -exec du -ah {} + > $OUT
echo >> $OUT
awk '{u=substr($1,length($1)); n=substr($1,1,length($1)-1); sum+=n*(u=="M"?1000:1)} END {print sum "K"}' $OUT >> $OUT
